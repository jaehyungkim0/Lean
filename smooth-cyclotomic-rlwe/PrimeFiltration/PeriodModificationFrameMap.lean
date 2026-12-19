import PrimeFiltration.PeriodMatrixArithmetic
import PrimeFiltration.PeriodImprovementEndpointRank

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- The written integer-linear map induced by a field-coordinate frame. -/
def periodFrameMap {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) :
    (Fin δ → Fin n → ℚ) →ₗ[ℤ] (Fin δ → Fin n → ℚ) :=
  let flat : (Fin δ → Fin n → ℚ) →ₗ[ℚ] (Fin δ × Fin n → ℚ) :=
    LinearMap.pi fun j =>
      (LinearMap.proj j.2 : (Fin n → ℚ) →ₗ[ℚ] ℚ).comp
        (LinearMap.proj j.1 : (Fin δ → Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
  let unflat : (Fin δ × Fin n → ℚ) →ₗ[ℚ] (Fin δ → Fin n → ℚ) :=
    LinearMap.pi fun i => LinearMap.pi fun j => LinearMap.proj (i,j)
  (unflat.comp ((periodBlockMatrix T B).mulVecLin.comp flat)).restrictScalars ℤ

theorem periodFrameMap_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (Fin (n i) → ℚ)}
    {v : ∀ i, Fin (δ i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hB : Poly Γ B) (hv : Poly Γ v) :
    Poly Γ fun i => periodFrameMap (T i) (B i) (v i) := by
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hδ
  have flat : Poly Γ fun i (j : Fin (δ i) × Fin (n i)) => v i j.1 j.2 :=
    Poly.lam (ed.prod en) ((hv.weaken.app Poly.var.fst).app Poly.var.snd)
  have out := Poly.mulVec (Poly.const (1 : ℚ)) (periodBlockMatrix_poly en ed ed hT hB) flat
  apply Poly.lam ed
  apply Poly.lam en.weaken
  let E := (Γ.all fun i => Fin (δ i)).all fun u => Fin (n u.1)
  have j : Poly E (fun u => (u.1.2.1,u.2.1)) := Poly.var.weaken.mk Poly.var
  exact out.weaken.weaken.app j

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodFrameMap_decode (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (B : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) (v : Fin δ → Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun j => (A j).image ZMod.val)
    let read := periodReadTableau θ (Equiv.refl (Fin δ))
    read (periodFrameMap T B v) = B.map θ.equivFun.symm *ᵥ read v := by
  exact periodBlockMatrix_mulVec hz pres size B (fun j => v j.1 j.2)

end PrimeFiltration.OneField
