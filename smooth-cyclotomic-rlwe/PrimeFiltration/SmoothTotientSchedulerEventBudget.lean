import PrimeFiltration.SmoothTotientSchedulerRunEvents
import PrimeFiltration.SmoothTotientSchedulerSettingCost
import PrimeFiltration.PeriodSchedulerEventCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField Real OneField
open scoped ENNReal

/-- The scheduler's left counter has polynomial magnitude. -/
private theorem smoothEventLeft_bounded {Γ : Ctx} {N δ : Γ.ι → ℕ} {η a : Γ.ι → ℚ}
    {P : ∀ i, Setting Const.boot (N i) (δ i) (η i)} (hη : Poly Γ η) (ha : Poly Γ a)
    (hδ : PBd Γ δ) : PBd Γ fun i => (P i).left (a i) := by
  have hτ : PBd Γ fun i => 4 * tau (δ i) := (hδ.pow 2).of_le fun _ => four_mul_tau_le
  have hl := PLog.of_bd hτ
  refine (((PBdR.natCast hτ).mul ((PLog.ratCast ha).div ((PLog.ratCast hη).div hl))).ceil.add
    (.const 1)).of_le fun i => ?_
  unfold Setting.left Setting.Astar
  split_ifs
  · push_cast; exact Nat.floor_le_ceil _
  · omega

private theorem smoothCyclesEventBound_bounded {Γ : Ctx} {p n δ D left shapes gap : Γ.ι → ℕ}
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hD : PolyU Γ D)
    (hl : PBd Γ left) (hs : PBd Γ shapes) (hg : PBd Γ gap)
    (space : Roomy Γ δ D) (two : ∀ i, 2 ≤ δ i) :
    PBd Γ fun i => periodDeterminantEventBound (p i) (n i) (D i) +
      periodCyclesEventBound (n i) (δ i) (D i) (left i) (shapes i) (gap i) := by
  have hdet := periodDeterminantEventBound_bounded hp hn hD
  have hreq := periodSchedulerRequestEventBound_bounded hn hδ hD hg space two
  unfold periodCyclesEventBound
  poly

set_option maxHeartbeats 3400000 in
theorem smoothSchedulerRun_events_bounded {Γ : Ctx} {cap p n δ : Γ.ι → ℕ} [∀ i, NeZero (p i)] {η : Γ.ι → ℚ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i+1) (δ i)}
    {planeScale : Γ.ι → ℚ} {laws : ∀ i, Laws (writtenPlaneSig (n i+1))} {failure : Γ.ι → ℝ}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B₀ : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB₀ : ∀ i j, (B₀ i j : F i) = θ i j)
    {D₀ : ∀ i, Matrix (Fin ((hz i).powerBasis ℚ).dim) (Fin (n i+1)) ℚ}
    (cols : ∀ i j, (D₀ i).col j = ((hz i).powerBasis ℚ).basis.equivFun ((B₀ i j : F i) : K i))
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ)) (degree : ∀ i, n i+1 ≤ p i)
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {one : ∀ i, Fin (n i+1) → ℚ}
    (hT : ∀ i, IsMultiplicationTable (θ i) (T i))
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (primePowerCalibration (cap i) (p i) (n i+1), δ i, η i))
    (space : Roomy Γ δ fun i => (setting (ok i)).D)
    (hc : PolyU Γ cap) (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hη : Poly Γ η)
    (hTable : Poly Γ T) (hx : Poly Γ x)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i))
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i)) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i))
        (primePowerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    ∃ E, PBd Γ E ∧ ∀ i, (smoothSchedulerRun (ok i) (U i) (x i) (enc i) (D₀ i) (T i)
      (one i) (planeScale i)).events (gauss.add (laws i)) ≤ (E i : ℝ≥0∞) := by
  let P i := setting (ok i)
  let D i := (P i).D
  let a i := periodInitialSlack (T i) (x i)
  let left i := (P i).left (a i)
  let gap i := ⌈2 * max 0 ((a i : ℝ) + (P i).c 2 + (P i).cQ + 2)⌉₊
  let shapes i := ((Enumeration.list : List (upTo (δ i) (D i))).map Subtype.val).length
  have hn' := hn.un_succ
  let N i := primePowerCalibration (cap i) (p i) (n i+1)
  have hN : Poly Γ N := primePowerCalibration_poly hc hp.toPoly hn'
  obtain ⟨_,hD,_,hΘ⟩ := smoothSchedulerSetting_poly hN hδ hη ok space
  have aPoly := periodInitialSlack_poly hn' hδ hTable hx
  have aBound := periodInitialSlack_bounded hn' hδ hTable hx
  have hleft : PBd Γ left := smoothEventLeft_bounded (P := P) hη aPoly hδ.bd
  have hgap : PBd Γ gap := by
    have Nbound := hD.bd.of_le fun i => schedulerDegree_le_settingD (ok i)
    have err : PBdR Γ fun i => (P i).c 2 := PBdR.cErr Nbound (fun i => (P i).one_le_N) hδ.bd (.const 2)
    have loss : PBdR Γ fun i => (P i).cQ := ((PBdR.ofNat 22).mul (PLog.natCast hΘ.toPoly)).congr fun i => by
      change 22 * Real.log (thetaOf (N i) (δ i) (D i) : ℝ) =
        22 * Real.log ((thetaOf (N i) (δ i) (D i) : ℚ) : ℝ)
      rw [Rat.cast_natCast]
    exact ((PBdR.ofNat 2).mul (PBdR.zero.max (((aBound.add err).add loss).add (PBdR.ofNat 2)))).ceil
  have hshapes : PBd Γ shapes := space.of_le fun i => by
    have subset : ((Enumeration.list : List (upTo (δ i) (D i))).map Subtype.val) ⊆ Shape.list (δ i) (D i) := by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha
      exact Shape.mem_list.2 (Shape.mem_upTo.1 b.2)
    have nodup : ((Enumeration.list : List (upTo (δ i) (D i))).map Subtype.val).Nodup :=
      (Enumeration.nodup (ι := upTo (δ i) (D i))).map Subtype.val_injective
    refine (nodup.length_le_of_subset subset).trans ((Shape.length_list_le (δ i) (D i)).trans ?_)
    unfold room
    refine (Nat.pow_le_pow_left (by omega : D i + 1 ≤ 2 * D i + 2) _).trans ?_
    exact Nat.pow_le_pow_right (by positivity) (by nlinarith [(ok i).two_le])
  refine ⟨_, smoothCyclesEventBound_bounded hp hn' hδ hD hleft hshapes hgap space (fun i => (ok i).two_le), ?_⟩
  intro i
  simpa only [Nat.cast_add] using smoothSchedulerRun_events (ok i) (hz i) (B₀ i) (hB₀ i)
    (short i) (degree i) (D₀ i) (cols i) (hT i) (one i) (hOne i) (U i) (x i) (enc i) (v₀ i)
    (lo i) (hi i) (laws i) (failure i) (plane i) (accurate i)

end PrimeFiltration
