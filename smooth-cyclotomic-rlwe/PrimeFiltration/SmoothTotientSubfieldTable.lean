import PrimeFiltration.SmoothTotientFixedIntegers
import PrimeFiltration.PeriodRelativeCoordinates

namespace PrimeFiltration

open QL Matrix Module

/-- Multiply two columns in the ambient power basis, then solve for their
coordinates in the indicated subfield basis. -/
noncomputable def subfieldProductTable {n d : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (A : Matrix (Fin n) (Fin d) ℚ) :
    Fin d → Fin d → Fin d → ℚ :=
  fun k i j => (pinv A *ᵥ periodProduct T (A.col i) (A.col j)) k

theorem subfieldProductTable_correct {K F : Type} [Field K] [Field F] [Algebra ℚ K] [Algebra ℚ F]
    {n d : ℕ} (b : Basis (Fin n) ℚ K) (c : Basis (Fin d) ℚ F) (f : F →ₐ[ℚ] K)
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable b T)
    {A : Matrix (Fin n) (Fin d) ℚ} (hA : ∀ j, A.col j = b.equivFun (f (c j))) :
    IsMultiplicationTable c (subfieldProductTable T A) := by
  have mat : A = LinearMap.toMatrix c b f.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact congrFun (hA j) i
  have act (z : Fin d → ℚ) : A *ᵥ z = b.equivFun (f (c.equivFun.symm z)) := by
    have e := f.toLinearMap.toMatrix_mulVec_repr c b (c.equivFun.symm z)
    change LinearMap.toMatrix c b f.toLinearMap *ᵥ c.equivFun (c.equivFun.symm z) =
      b.equivFun (f (c.equivFun.symm z)) at e
    simpa only [mat, LinearEquiv.apply_symm_apply] using e
  have inj : Function.Injective A.mulVec := fun u v h =>
    c.equivFun.symm.injective (f.injective (b.equivFun.injective ((act u).symm.trans (h.trans (act v)))))
  intro k i j
  have e : periodProduct T (A.col i) (A.col j) = A *ᵥ c.equivFun (c i * c j) := by
    apply b.equivFun.symm.injective
    rw [decode_periodProduct_of_table hT, hA, hA, act]
    simp
  change (pinv A *ᵥ periodProduct T (A.col i) (A.col j)) k = _
  rw [e, mulVec_mulVec, pinv_mul_eq_one inj, one_mulVec]
  rfl

theorem subfieldProductTable_poly {Γ : Ctx} {n d : Γ.ι → ℕ}
    {T : ∀ x, Fin (n x) → Fin (n x) → Fin (n x) → ℚ}
    {A : ∀ x, Matrix (Fin (n x)) (Fin (d x)) ℚ}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hT : Poly Γ T) (hA : Poly Γ A) :
    Poly Γ fun x => subfieldProductTable (T x) (A x) := by
  let ed := PolyEnum.fin hd
  have inv := Poly.pinv (QL.Poly.const (1 : ℚ)) ed hA (hκ := PolyEnum.fin hn)
  apply Poly.lam ed
  apply Poly.lam ed.weaken
  apply Poly.lam ed.weaken.weaken
  let Δ := Γ.all fun x => Fin (d x)
  let Ω := Δ.all fun x => Fin (d x.1)
  let Θ := Ω.all fun x => Fin (d x.1.1)
  have i : Poly Θ (fun x => x.1.2.1) := Poly.var.weaken
  have j : Poly Θ (fun x => x.2.1) := Poly.var
  have col (a : ∀ x : Θ.ι, Fin (d x.1.1.1)) (ha : Poly Θ a) :
      Poly Θ fun x => (A x.1.1.1).col (a x) :=
    Poly.lam (PolyEnum.fin hn).weaken.weaken.weaken
      ((hA.weaken.weaken.weaken.weaken.app Poly.var).app ha.weaken)
  have prod := periodProduct_poly hT.weaken.weaken.weaken (col _ i) (col _ j)
  exact (Poly.mulVec (QL.Poly.const (1 : ℚ)) inv.weaken.weaken.weaken prod).app Poly.var.weaken.weaken

end PrimeFiltration
