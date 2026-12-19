import PrimeFiltration.SmoothTotientTowerChildReply
import PrimeFiltration.PeriodTowerChildReplyCost
import PrimeFiltration.PeriodTowerResolveCost
import PrimeFiltration.SmoothTotientSchedulerRunFeas
import QL.P01.Counts.Sizes.Stages

namespace PrimeFiltration

open QL QL.P01 QL.Approx QL.Boot QL.Shape QL.Square Matrix Module NumberField OneField

set_option maxHeartbeats 6500000 in
theorem smoothTowerChildReply_feas {Γ : Ctx} {cap p n m d : Γ.ι → ℕ} [∀ i, NeZero (p i)]
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {U : ∀ i, LatData (F i) (Fin (2*d i))} {x : ∀ i, WrittenLattice (n i+1) (2*d i)}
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
    (ok : ∀ i, ParOk (primePowerCalibration (cap i) (p i) (n i+1), 2*d i, 1))
    (space : Roomy Γ (fun i => 2*d i) fun i => (setting (ok i)).D)
    (hc : PolyU Γ cap) (hp : PolyU Γ p) (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d)
    (hD₀ : Poly Γ D₀) (hDim : PolyU Γ fun i => ((hz i).powerBasis ℚ).dim)
    (hTable : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    {Tup : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i+1)) ℚ}
    {x₀ : Γ.ι → ℚ} {ids : ∀ i, Fin (d i) → Fin (m i)}
    {J : ∀ i, Matrix (Fin (2*d i)) (Fin (2*d i)) (Fin (n i+1) → ℚ)}
    (hScale : Poly Γ planeScale) (hUp : Poly Γ Tup) (hE : Poly Γ E) (hx₀ : Poly Γ x₀)
    (hids : Poly Γ ids) (hJ : Poly Γ J)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ primePowerCallTheta (cap i) (p i) (n i+1) (2*d i) 1)
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (primePowerCallTheta (cap i) (p i) (n i+1) (2*d i) 1) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (primePowerCallTheta (cap i) (p i) (n i+1) (2*d i) 1)
        (primePowerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) fun i =>
      smoothTowerChildReply (ok i) (U i) (x i) (enc i) (D₀ i) (one i) (Tup i) (T i) (E i)
        (x₀ i) (ids i) (J i) (planeScale i) := by
  let δ i := 2*d i
  let P i := setting (ok i)
  let N i := primePowerCalibration (cap i) (p i) (n i+1)
  let Θ i := thetaOf (N i) (δ i) (P i).D
  let R i := smoothSchedulerKit (θ i) (U i).lat ((n i+1)*p i) (N i) (P i).M (Θ i) (T i) (one i) (x i)
  let S i := (R i).Tab (P i).D × (List (R i).Sub × (R i).Tab (P i).D)
  let ans i := (baseAns cs).add (writtenPlaneAnswers (n i+1) power)
  let run i := smoothSchedulerRun (ok i) (U i) (x i) (enc i) (D₀ i) (T i) (one i) (planeScale i)
  let Δ := Γ.ext S fun i y => (run i).Out (ans i) y
  have hδ := (Poly.un_const 2).un_mul hd
  have hn' := hn.un_succ
  have hN := primePowerCalibration_poly hc hp.toPoly hn'
  have hη : Poly Γ (fun _ => (1 : ℚ)) := QL.Poly.const 1
  obtain ⟨_,hD,_,_⟩ := smoothSchedulerSetting_poly hN hδ hη ok space
  have bound := periodInitialSlack_poly hn' hδ hTable hx
  have bnd := periodInitialSlack_bounded hn' hδ hTable hx
  have computation : Feas Γ ans run :=
    smoothSchedulerRun_feas cs power hz B₀ hB₀ cols short degree hT hOne enc v₀ ok space
      hc hp hn hδ hη hD₀ hDim hTable ho hx hScale lo hi plane accurate
  unfold smoothTowerChildReply
  refine computation.bind (.step [] ?_)
  have out : Poly Δ fun i => i.2.1 := Poly.var
  have row (i : Γ.ι) (v : Place (F i)) : ∑ j, |v (θ i j)| ≤ (((n i+1)*p i : ℕ) : ℝ) :=
    (Finset.sum_le_sum (fun j _ => short i v j)).trans_eq (by simp [Nat.cast_mul])
  obtain ⟨_,_,fast⟩ := smoothSchedulerModel_exists_fast (Γ := Δ) hn.weaken hδ.weaken hp.toPoly.weaken hN.weaken
    hx.weaken hη.weaken bound.weaken bnd.weaken hTable.weaken ho.weaken (fun i => hT i.1)
    (fun i => hOne i.1) (fun i => B₀ i.1) (fun i => hB₀ i.1) (fun i => row i.1)
    (fun i => enc i.1) (fun i => v₀ i.1) (fun i => ok i.1) space.weaken
  have hR : Kit.Fast Δ (fun i => R i.1) := fast.kit
  have pos (i : Δ.ι) : 0 < δ i.1 := two_pos.trans_le (ok i.1).two_le
  have room (i : Δ.ι) : 1 ≤ (P i.1).D := (four_le_DOf (ok i.1)).trans' (by decide)
  obtain ⟨first, enum⟩ := periodTowerFundamentalIndex_poly hδ.weaken hD.weaken space.weaken hR out.snd.snd room
  have form := periodTowerTerminalForm_poly hδ.weaken pos enum first
  exact smoothTowerResolve_poly hp.toPoly.weaken hn'.weaken hm.weaken hd.weaken hUp.weaken
    hTable.weaken hE.weaken hx₀.weaken hids.weaken hx.weaken hJ.weaken form out.snd.fst

end PrimeFiltration
