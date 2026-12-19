import PrimeFiltration.PeriodRelativeRestriction
import QL.Lattice.Hermitian.Filtration.Scale

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

variable {F L I J : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra F L] [Fintype I] [Fintype J] [IsTotallyReal L]

/-- Multiplication by an upper-field element is bounded in the normalized
restriction metric by its largest absolute value at a real place. -/
theorem periodRelativeRestriction_mul_opLe (β : Basis J F (I → L))
    (M N : HermitianLattice L I) (G : Matrix I I L)
    (hM : M.metric.Over G) (hN : N.metric.Over G) (a : L) {C : ℝ} (C0 : 0 ≤ C)
    (bound : ∀ w : Place L, |w a| ≤ C) :
    (periodRelativeRestriction β M G hM).OpLe (mulMat β a)
      (periodRelativeRestriction β N G hN).metric (fun _ => C) := by
  let M' := periodRelativeRestriction β M G hM
  let N' := periodRelativeRestriction β N G hN
  have norm {P : HermitianLattice L I} (hP : P.metric.Over G) (v : Place F) (x : I → L) :
      (periodRelativeRestriction β P G hP).metric.squaredNormAt v (β.equivFun x) =
        (finrank F L : ℝ)⁻¹ * ∑ w ∈ v.above L, (w ∘ x) ⬝ᵥ G.map w *ᵥ (w ∘ x) := by
    have over : (periodRelativeRestriction β P G hP).metric.Over (periodRelativeTraceGram β G) :=
      Metric.over_ofE _ _
    rw [Metric.squaredNormAt_real, over v]
    exact periodRelativeTraceGram_quad β G v x
  refine (M'.opLe_iff (h' := N'.metric) (fun _ => C0)).2 fun v x _ => ?_
  obtain ⟨y, rfl⟩ := β.equivFun.surjective x
  change N'.metric.squaredNormAt v (mulMat β a *ᵥ β.equivFun y) ≤ C^2 * M'.metric.squaredNormAt v (β.equivFun y)
  rw [mulMat_mulVec, norm hN, norm hM, mul_left_comm (C ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 (Nat.cast_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have scalar : (w ∘ (a • y)) = w a • (w ∘ y) := by
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  rw [scalar, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← pow_two]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [abs_nonneg (w a), bound w, sq_abs (w a)])
    (by simpa [star_trivial] using (hM.totPos w).posSemidef.dotProduct_mulVec_nonneg (w ∘ y))

end PrimeFiltration.OneField
