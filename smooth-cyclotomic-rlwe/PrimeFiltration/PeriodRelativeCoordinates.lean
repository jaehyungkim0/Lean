import PrimeFiltration.PeriodRelativeGreedyWritten
import Mathlib.RingTheory.AlgebraTower

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField
open scoped PRing

/-- Columns of the nested rational basis in the old absolute coordinates. -/
def periodRelativeFrame {n m d : ℕ} (rows : Fin (m*n) → Fin m → ℚ)
    (ids : Fin d → Fin m) : Matrix (Fin m) (Fin (d*n)) ℚ :=
  Matrix.of fun i q =>
    let a := finProdFinEquiv.symm q
    rows (finProdFinEquiv (ids a.1,a.2)) i

/-- Coordinates in the selected relative basis, written as consecutive
lower-field rational coordinate vectors. -/
noncomputable def periodRelativeFrameInv {n m d : ℕ} (rows : Fin (m*n) → Fin m → ℚ)
    (ids : Fin d → Fin m) : Matrix (Fin (d*n)) (Fin m) ℚ :=
  let R := periodRelativeFrame rows ids
  pinv R

theorem periodRelativeFrame_poly {Γ : Ctx} {n m d : Γ.ι → ℕ}
    {rows : ∀ i, Fin (m i * n i) → Fin (m i) → ℚ} {ids : ∀ i, Fin (d i) → Fin (m i)}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d) (hr : Poly Γ rows) (hi : Poly Γ ids) :
    Poly Γ fun i => periodRelativeFrame (n := n i) (rows i) (ids i) := by
  let Ω := (Γ.all fun i => Fin (m i)).all fun a => Fin (d a.1 * n a.1)
  have pair : Poly Ω fun a => finProdFinEquiv.symm a.2.1 :=
    hn.toPoly.weaken.weaken.fin_prodEquiv_symm Poly.var
  have row : Poly Ω fun a => finProdFinEquiv (ids a.1.1 (finProdFinEquiv.symm a.2.1).1,
      (finProdFinEquiv.symm a.2.1).2) :=
    hn.toPoly.weaken.weaken.fin_prodEquiv ((hi.weaken.weaken.app pair.fst).mk pair.snd)
  exact Poly.lam (PolyEnum.fin hm) (Poly.lam (PolyEnum.fin (hd.un_mul hn)).weaken
    ((hr.weaken.weaken.app row).app Poly.var.weaken))

theorem periodRelativeFrameInv_poly {Γ : Ctx} {n m d : Γ.ι → ℕ}
    {rows : ∀ i, Fin (m i * n i) → Fin (m i) → ℚ} {ids : ∀ i, Fin (d i) → Fin (m i)}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d) (hr : Poly Γ rows) (hi : Poly Γ ids) :
    Poly Γ fun i => periodRelativeFrameInv (n := n i) (rows i) (ids i) := by
  let em := PolyEnum.fin hm
  let edn := PolyEnum.fin (hd.un_mul hn)
  have R := periodRelativeFrame_poly hn hm hd hr hi
  exact Poly.pinv (Poly.const (1 : ℚ)) edn R (hκ := em)

/-- The inverse transports an upper rational coordinate vector to the
successive lower coordinate vectors of its relative basis expansion. -/
theorem periodRelativeFrameInv_spec {F L : Type} [Field F] [Field L]
    [Algebra ℚ F] [Algebra ℚ L] [Algebra F L] [IsScalarTower ℚ F L]
    {n m d : ℕ} (α : Basis (Fin n) ℚ F) (β : Basis (Fin m) ℚ L)
    (b : Basis (Fin d) F L) (rows : Fin (m*n) → Fin m → ℚ) (ids : Fin d → Fin m)
    (idSpec : ∀ j, b j = β (ids j))
    (rowSpec : ∀ j a, β.equivFun.symm (rows (finProdFinEquiv (j,a))) = (α a) • β j)
    (x : Fin m → ℚ) (j : Fin d) (a : Fin n) :
    ((periodRelativeFrameInv rows ids) *ᵥ x) (finProdFinEquiv (j,a)) =
      α.repr (b.repr (β.equivFun.symm x) j) a := by
  classical
  let c := (α.smulTower' b).reindex finProdFinEquiv
  let R := periodRelativeFrame rows ids
  have Rentry (i : Fin m) (q : Fin (d*n)) : R i q = β.repr (c q) i := by
    obtain ⟨⟨k,u⟩,rfl⟩ := finProdFinEquiv.surjective q
    have r := congrFun (congrArg β.equivFun (rowSpec (ids k) u)) i
    simpa only [R, c, periodRelativeFrame, Matrix.of_apply, Basis.reindex_apply,
      Equiv.symm_apply_apply, Basis.smulTower'_apply, idSpec k, LinearEquiv.apply_symm_apply, Basis.equivFun_apply] using r
  have eqR : R = LinearMap.toMatrix c β LinearMap.id := by
    ext i q
    rw [LinearMap.toMatrix_apply, LinearMap.id_apply, Rentry]
  have onVec (z : Fin (d*n) → ℚ) : R *ᵥ z = β.equivFun (c.equivFun.symm z) := by
    rw [eqR]
    have e := LinearMap.toMatrix_mulVec_repr c β (LinearMap.id : L →ₗ[ℚ] L) (c.equivFun.symm z)
    change (LinearMap.toMatrix c β LinearMap.id) *ᵥ c.equivFun (c.equivFun.symm z) =
      β.equivFun (LinearMap.id (c.equivFun.symm z)) at e
    simpa only [LinearEquiv.apply_symm_apply, LinearMap.id_apply] using e
  have injective : Function.Injective R.mulVec := fun z w h =>
    c.equivFun.symm.injective (β.equivFun.injective ((onVec z).symm.trans (h.trans (onVec w))))
  have eval : R *ᵥ c.equivFun (β.equivFun.symm x) = x := by
    rw [onVec, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  have solve : periodRelativeFrameInv rows ids *ᵥ x = c.equivFun (β.equivFun.symm x) := by
    change pinv R *ᵥ x = _
    nth_rw 1 [← eval]
    rw [mulVec_mulVec, pinv_mul_eq_one injective, one_mulVec]
  rw [solve]
  simp only [c, Basis.equivFun_apply, Basis.repr_reindex_apply, Equiv.symm_apply_apply, Basis.smulTower'_repr]

end PrimeFiltration.OneField
