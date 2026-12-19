import QL.NumberField.Place.Above
import QLStatement.P01.Lemmas.Three.Tower

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField
open scoped BigOperators

variable {F L I J : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra F L] [Fintype I] [Fintype J]

/-- The restriction metric in an arbitrary basis of the underlying
F-vector space. The relative trace is divided by the relative degree. -/
noncomputable def periodRelativeTraceGram (β : Basis J F (I → L)) (G : Matrix I I L) : Matrix J J F :=
  .of fun i j => (finrank F L : F)⁻¹ * Algebra.trace F L (β i ⬝ᵥ G *ᵥ β j)

variable [IsTotallyReal L]

omit [Fintype J] in
/-- At a real place the written trace metric is the average of the
congruences at the real places above it. -/
theorem periodRelativeTraceGram_map (β : Basis J F (I → L)) (G : Matrix I I L) (v : Place F) :
    (periodRelativeTraceGram β G).map v =
      (finrank F L : ℝ)⁻¹ • ∑ w ∈ v.above L, (upAt β w)ᵀ * G.map w * upAt β w := by
  classical
  apply Matrix.ext
  intro i j
  have block (w : Place L) :
      ((upAt β w)ᵀ * G.map w * upAt β w) i j = w (β i ⬝ᵥ G *ᵥ β j) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.map_apply, upAt, Matrix.of_apply,
      dotProduct, mulVec, map_sum, map_mul]
  simp only [periodRelativeTraceGram, Matrix.of_apply, Matrix.map_apply, map_mul, map_inv₀,
    map_natCast, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  rw [← v.sum_above]
  exact congrArg ((finrank F L : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun w _ => (block w).symm)

omit [NumberField F] [Fintype I] [IsTotallyReal L] in
theorem periodRelativeTraceGram_up (β : Basis J F (I → L)) (v : Place F) {w : Place L}
    (above : w ∈ v.above L) (c : J → F) :
    upAt β w *ᵥ (v ∘ c) = w ∘ β.equivFun.symm c := by
  classical
  have down := Place.mem_above.1 above
  funext i
  simp only [upAt, mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Basis.equivFun_symm_apply,
    Finset.sum_apply, Pi.smul_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, map_mul]
  have atPlace : w (algebraMap F L (c a)) = v (c a) := RingHom.congr_fun down (c a)
  rw [atPlace, mul_comm]

end PrimeFiltration.OneField
