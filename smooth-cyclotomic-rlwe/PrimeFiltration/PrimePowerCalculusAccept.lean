import PrimeFiltration.PrimePowerSketchAccept
import PrimeFiltration.PeriodCalculusAccept

namespace PrimeFiltration

open QL QL.Descent Matrix Module NumberField OneField
open scoped MatrixOrder

variable {n r u d s : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    {I J α : Type} {ιs : α → Type} [Fintype I] [Fintype J] [∀ a, Fintype (ιs a)]

/-- The written tests compare the intrinsic forms in tableau coordinates,
using arbitrary chosen enumerations of the two finite tableau sets. -/
theorem primePowerSketchAccept_transported (hT : IsMultiplicationTable θ T)
    (C : Calculus F I J (Fin d) α ιs) (e : Fin r ≃ I) (f : Fin u ≃ J)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (liftCap : Matrix (Fin u) (Fin u) (Fin n → ℚ)) (rows : Fin s → Fin r → Fin n → ℚ)
    (project : ((P.map θ.equivFun.symm)ᵀ) = C.projMat.submatrix (Prod.map e e) (Prod.map e e))
    (lift : ∀ x : Fin r → F, Matrix.ofPairs (L.map θ.equivFun.symm *ᵥ x) =
      (C.lift₀ (x ∘ e.symm)).submatrix f f)
    (X G : Matrix I I F) (H : Matrix J J F)
    (metric : B.map θ.equivFun.symm = X.submatrix e e)
    (cap_eq : cap.map θ.equivFun.symm = G.submatrix e e)
    (liftCap_eq : liftCap.map θ.equivFun.symm = H.submatrix f f) :
    let z (l : Fin s) := fun q => θ.equivFun.symm (rows l (e.symm q))
    let empirical := (s : F)⁻¹ • ∑ l, sqf (z l)
    periodSketchAccept T P L B cap liftCap rows ↔
      AbsLe (C.proj (X - empirical)) G ∧ ∀ l, AbsLe (C.lift₀ (z l)) H := by
  let read := θ.equivFun.symm
  let z (l : Fin s) := fun q => read (rows l (e.symm q))
  let empirical := (s : F)⁻¹ • ∑ l, sqf (z l)
  have cov : ((s : F)⁻¹ • ∑ l, sqf (fun j => read (rows l j))) = empirical.submatrix e e := by
    apply Matrix.ext
    intro a b
    simp only [empirical, z, sqf, Matrix.smul_apply, Matrix.submatrix_apply,
      Matrix.sum_apply, Matrix.vecMulVec_apply, Equiv.symm_apply_apply]
  have written := primePowerSketchAccept_iff hT P L B cap liftCap rows
  dsimp only at written ⊢
  refine written.trans ?_
  rw [metric, cap_eq, liftCap_eq, project, cov]
  have same :
      Matrix.ofPairs ((X.submatrix e e - empirical.submatrix e e).uncurry ᵥ*
        C.projMat.submatrix (Prod.map e e) (Prod.map e e)) =
      (C.proj (X - empirical)).submatrix e e := by
    let ee := e.prodCongr e
    change Matrix.ofPairs (((X - empirical).uncurry ∘ ee) ᵥ* C.projMat.submatrix ee ee) = _
    rw [Matrix.submatrix_vecMul_equiv]
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    rfl
  rw [same, periodAbsLe_submatrix_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro l
  rw [lift, periodAbsLe_submatrix_iff]
  rfl

end PrimeFiltration
