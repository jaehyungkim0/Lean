import PrimeFiltration.PeriodImprovementPlaneForm
import QL.P01.Descent.Pair

namespace PrimeFiltration.OneField

open QL QL.Descent QL.RankTwo Matrix NumberField Module
open scoped MatrixOrder

variable {E I : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I]

def periodPlaneMap (ξ χ : I → E) : Matrix (Fin 2) I E := .of ![ξ, χ]

omit [Fintype I] [DecidableEq I] in
theorem periodPlaneMap_gram (r : ℚ) (t : E) (ξ χ : I → E) :
    (periodPlaneMap ξ χ)ᵀ * gram r t * periodPlaneMap ξ χ =
      (r : E) • sqf (ξ-t • χ) + ((1/r : ℚ) : E) • sqf χ := by
  apply Matrix.ext
  intro i j
  simp only [periodPlaneMap, RankTwo.gram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.add_apply, Matrix.smul_apply, sqf, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, one_div, Rat.cast_inv]
  ring

omit [DecidableEq I] [NumberField E] in
theorem periodPlaneMap_span_iff (ξ χ x : I → E) (z : E) :
    periodPlaneMap ξ χ *ᵥ x ∈ Submodule.span E {![z, 1]} ↔ (ξ-z • χ) ⬝ᵥ x = 0 := by
  rw [Submodule.mem_span_singleton, sub_dotProduct, smul_dotProduct, sub_eq_zero]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun e => ⟨χ ⬝ᵥ x,
    funext (Fin.forall_fin_two.2 ⟨(mul_comm ..).trans e.symm, mul_one _⟩)⟩⟩
  rw [← show a*z = ξ ⬝ᵥ x from congrFun ha 0, ← show a*1 = χ ⬝ᵥ x from congrFun ha 1,
    mul_one, smul_eq_mul, mul_comm]

omit [DecidableEq I] in
theorem periodPlaneMap_valued {S : NLat E I} {ξ χ : I → E} {q : Query E}
    (hξ : ξ ∈ dualModule S.carrierModule) (hχ : χ ∈ dualModule S.carrierModule)
    {H : Matrix (Fin 2) (Fin 2) E} (h : q.lat.HasIntegralValues H) :
    S.HasIntegralValues ((periodPlaneMap ξ χ)ᵀ * H * periodPlaneMap ξ χ) := by
  let f := periodPlaneMap ξ χ
  have mem (x : I → E) (hx : x ∈ S.carrierModule) : f *ᵥ x ∈ q.lat.carrierModule :=
    (mem_plane q.r_pos q.t).2 (Fin.forall_fin_two.2 ⟨hξ x hx, hχ x hx⟩)
  intro x hx y hy
  change IsIntegral ℤ (x ⬝ᵥ (fᵀ * H * f) *ᵥ y)
  rw [form_pull]
  exact h _ (mem x hx) _ (mem y hy)

end PrimeFiltration.OneField
