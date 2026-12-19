import PrimeFiltration.PeriodCalculusMaps
import PrimeFiltration.PeriodSketchFromMetric

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix Module NumberField
open scoped MatrixOrder

variable {ι κ : Type}

private theorem reindex_totLe {E : Type} [Field E] (e : κ ≃ ι) {X G : Matrix ι ι E}
    (h : TotLe X G) : TotLe (X.submatrix e e) (G.submatrix e e) := by
  intro v
  have h' := (Matrix.le_iff.1 (h v)).submatrix e
  apply Matrix.le_iff.2
  exact h'

theorem periodAbsLe_submatrix_iff {E : Type} [Field E] (e : κ ≃ ι) (X G : Matrix ι ι E) :
    AbsLe (X.submatrix e e) (G.submatrix e e) ↔ AbsLe X G := by
  have forward {P Q : Matrix ι ι E}
      (h : TotLe (P.submatrix e e) (Q.submatrix e e)) : TotLe P Q := by
    simpa only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] using
      reindex_totLe e.symm h
  exact ⟨fun h => ⟨forward h.1, forward h.2⟩,
    fun h => ⟨reindex_totLe e h.1, reindex_totLe e h.2⟩⟩

variable {p n r u d s : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    {I J α : Type} {ιs : α → Type} [Fintype I] [Fintype J] [∀ a, Fintype (ιs a)]

/-- The written tests compare the intrinsic forms in tableau coordinates,
using arbitrary chosen enumerations of the two finite tableau sets. -/
theorem periodSketchAccept_transported (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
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
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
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
  have written := periodSketchAccept_iff hz pres size realField P L B cap liftCap rows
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

end PrimeFiltration.OneField
