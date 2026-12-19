import PrimeFiltration.PeriodSchedulerEventCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField Real
open scoped ENNReal

/-- The scheduler's left counter has polynomial magnitude. -/
private theorem periodEventLeft_bounded {Γ : Ctx} {N δ : Γ.ι → ℕ} {η a : Γ.ι → ℚ}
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

private theorem periodCyclesEventBound_bounded {Γ : Ctx} {p n δ D left shapes gap : Γ.ι → ℕ}
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hD : PolyU Γ D)
    (hl : PBd Γ left) (hs : PBd Γ shapes) (hg : PBd Γ gap)
    (space : Roomy Γ δ D) (two : ∀ i, 2 ≤ δ i) :
    PBd Γ fun i => periodDeterminantEventBound (p i) (n i) (D i) +
      periodCyclesEventBound (n i) (δ i) (D i) (left i) (shapes i) (gap i) := by
  have hdet := periodDeterminantEventBound_bounded hp hn hD
  have hreq := periodSchedulerRequestEventBound_bounded hn hδ hD hg space two
  unfold periodCyclesEventBound
  poly

set_option maxHeartbeats 2500000 in
/-- A polynomial magnitude bound for the expected events of the initialized
scheduler, with the Gaussian law and the stated accurate plane laws. -/
theorem periodDyadicSchedulerCycles_events_bounded
    {Γ : Ctx} {p n δ : Γ.ι → ℕ} {η scale : Γ.ι → ℚ} [∀ i, Fact (p i).Prime]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {A : ∀ i, Fin (n i+1) → Finset (ZMod (p i))}
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i+1) (δ i)}
    {laws : ∀ i, Laws (writtenPlaneSig (n i+1))} {failure : Γ.ι → ℝ}
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hη : Poly Γ η)
    (hx : Poly Γ x) (hCells : Poly Γ fun i => writeCells (A i))
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (F i) (K i))
    (realField : ∀ i (w : F i →+* ℂ), ∃ v : F i →+* ℝ, w = Complex.ofRealHom.comp v)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i+1), δ i, η i))
    (space : Roomy Γ δ fun i => (periodSchedulerSetting (ok i)).D)
    (lo : ∀ i, 1 ≤ scale i) (hi : ∀ i, scale i ≤ periodSchedulerCallTheta (p i) (n i+1) (δ i) (η i))
    (plane : ∀ i t, ∀ μ ∈ laws i (writtenImprovementPlaneQuery
        (periodSchedulerCallTheta (p i) (n i+1) (δ i) (η i)) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (periodSchedulerCallTheta (p i) (n i+1) (δ i) (η i))
        (periodSchedulerCallTheta_pow (ok i)) (scale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    ∃ B, PBd Γ B ∧ ∀ i, (periodDyadicSchedulerCycles (ok i) (U i) (x i) (enc i) (A i) (scale i)).events
      (gauss.add (laws i)) ≤ (B i : ℝ≥0∞) := by
  let P i := periodSchedulerSetting (ok i)
  let D i := (P i).D
  let T i := periodMultiplicationTable (p i) (fun a => (A i a).image ZMod.val)
  let a i := periodInitialSlack (T i) (x i)
  let left i := (P i).left (a i)
  let gap i := ⌈2 * max 0 ((a i : ℝ) + (P i).c 2 + (P i).cQ + 2)⌉₊
  let shapes i := ((Enumeration.list : List (upTo (δ i) (D i))).map Subtype.val).length
  have hn' : PolyU Γ fun i => n i + 1 := hn.un_add (Poly.un_const 1)
  have hT : Poly Γ T := (periodMultiplicationTable_poly hp.toPoly (readPeriodCells_poly hn' hCells)).congr
    fun i => congrArg (periodMultiplicationTable (p i)) (readPeriodCells_write (A i))
  have hD : PolyU Γ D := (periodSchedulerSetting_poly hp hn' hδ hη ok space).2.1
  have ha : Poly Γ a := periodInitialSlack_poly hn' hδ hT hx
  have hleft : PBd Γ left := periodEventLeft_bounded (P := P) hη ha hδ.bd
  have hgap : PBd Γ gap := periodSchedulerGap_bounded hp hn' hδ hη ok
    (periodInitialSlack_bounded hn' hδ hT hx) space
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
  refine ⟨_, periodCyclesEventBound_bounded hp hn' hδ hD hleft hshapes hgap space
    (fun i => (ok i).two_le), ?_⟩
  intro i
  simpa only [Nat.cast_add] using (periodDyadicSchedulerCycles_events (ok i) (hz i) (pres i) (size i) (realField i)
    (U i) (x i) (enc i) (v₀ i) (lo i) (hi i) (laws i) (failure i) (plane i) (accurate i))

end PrimeFiltration.OneField
