import PrimeFiltration.SmoothTotientSchedulerRunFeas
import PrimeFiltration.SmoothTotientSchedulerEventBudget
import PrimeFiltration.SmoothTotientSchedulerApproximation

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField OneField
open scoped ENNReal

set_option maxHeartbeats 4500000 in
theorem smoothSchedulerApproximation_feas {Γ : Ctx} {cap p n δ : Γ.ι → ℕ} [∀ i, NeZero (p i)]
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {x : ∀ i, WrittenLattice (n i+1) (δ i)}
    {planeScale : Γ.ι → ℚ} {laws : ∀ i, Laws (writtenPlaneSig (n i+1))} {failure : Γ.ι → ℝ}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B₀ : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB₀ : ∀ i j, (B₀ i j : F i) = θ i j)
    {D₀ : ∀ i, Matrix (Fin ((hz i).powerBasis ℚ).dim) (Fin (n i+1)) ℚ}
    (cols : ∀ i j, (D₀ i).col j = ((hz i).powerBasis ℚ).basis.equivFun ((B₀ i j : F i) : K i))
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ)) (degree : ∀ i, n i+1 ≤ p i)
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {one : ∀ i, Fin (n i+1) → ℚ}
    (hT : ∀ i, IsMultiplicationTable (θ i) (T i))
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (valid : ∀ i, ∃ U : LatData (F i) (Fin (δ i)), IsEncodingOf (θ i) (x i) U.lat)
    (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (primePowerCalibration (cap i) (p i) (n i+1), δ i, periodExactTolerance (n i+1)))
    (space : Roomy Γ δ fun i => (setting (ok i)).D)
    (hc : PolyU Γ cap) (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hD₀ : Poly Γ D₀) (hDim : PolyU Γ fun i => ((hz i).powerBasis ℚ).dim)
    (hTable : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hScale : Poly Γ planeScale)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (periodExactTolerance (n i+1)))
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (periodExactTolerance (n i+1))) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (periodExactTolerance (n i+1)))
        (primePowerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) fun i =>
      smoothSchedulerApproximation (θ := θ i) (ok i) (T i) (D₀ i) (one i) (planeScale i) (x i) := by
  let U i := (valid i).choose
  let enc i := (valid i).choose_spec
  have hn' := hn.un_succ
  have hη : Poly Γ fun i => periodExactTolerance (n i+1) :=
    (QL.Poly.const (1 : ℚ)).rat_div ((QL.Poly.const (4 : ℚ)).rat_mul hn'.toPoly.rat_natCast)
  have cost := smoothSchedulerRun_feas cs power hz B₀ hB₀ cols short degree hT hOne enc v₀ ok space
    hc hp hn hδ hη hD₀ hDim hTable ho hx hScale lo hi plane accurate
  exact (cost.bind (Feas.step [] (Poly.var.snd.fst.list_map Poly.var.val))).congr fun i => by
    classical
    unfold smoothSchedulerApproximation
    rw [dite_eq_left (valid i)]

set_option maxHeartbeats 4200000 in
theorem smoothSchedulerApproximation_events_bounded {Γ : Ctx} {cap p n δ : Γ.ι → ℕ} [∀ i, NeZero (p i)]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {x : ∀ i, WrittenLattice (n i+1) (δ i)}
    {planeScale : Γ.ι → ℚ} {laws : ∀ i, Laws (writtenPlaneSig (n i+1))} {failure : Γ.ι → ℝ}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B₀ : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB₀ : ∀ i j, (B₀ i j : F i) = θ i j)
    {D₀ : ∀ i, Matrix (Fin ((hz i).powerBasis ℚ).dim) (Fin (n i+1)) ℚ}
    (cols : ∀ i j, (D₀ i).col j = ((hz i).powerBasis ℚ).basis.equivFun ((B₀ i j : F i) : K i))
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ)) (degree : ∀ i, n i+1 ≤ p i)
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {one : ∀ i, Fin (n i+1) → ℚ}
    (hT : ∀ i, IsMultiplicationTable (θ i) (T i))
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (valid : ∀ i, ∃ U : LatData (F i) (Fin (δ i)), IsEncodingOf (θ i) (x i) U.lat)
    (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (primePowerCalibration (cap i) (p i) (n i+1), δ i, periodExactTolerance (n i+1)))
    (space : Roomy Γ δ fun i => (setting (ok i)).D)
    (hc : PolyU Γ cap) (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hTable : Poly Γ T) (hx : Poly Γ x)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (periodExactTolerance (n i+1)))
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (periodExactTolerance (n i+1))) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (periodExactTolerance (n i+1)))
        (primePowerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    ∃ E, PBd Γ E ∧ ∀ i, (smoothSchedulerApproximation (θ := θ i)
      (ok i) (T i) (D₀ i) (one i) (planeScale i) (x i)).events (gauss.add (laws i)) ≤ (E i : ℝ≥0∞) := by
  let U i := (valid i).choose
  let enc i := (valid i).choose_spec
  have hn' := hn.un_succ
  have hη : Poly Γ fun i => periodExactTolerance (n i+1) :=
    (QL.Poly.const (1 : ℚ)).rat_div ((QL.Poly.const (4 : ℚ)).rat_mul hn'.toPoly.rat_natCast)
  obtain ⟨E,hE,run⟩ := smoothSchedulerRun_events_bounded hz B₀ hB₀ cols short degree hT hOne enc v₀ ok space
    hc hp hn hδ hη hTable hx lo hi plane accurate
  refine ⟨E,hE,fun i => ?_⟩
  classical
  unfold smoothSchedulerApproximation
  rw [dite_eq_left (valid i)]
  exact (Alg.wp_bind_le (r' := 0) ((gauss.add (laws i)).good 1) (run i)
    (fun _ _ => le_rfl)).trans_eq (add_zero _)

end PrimeFiltration
