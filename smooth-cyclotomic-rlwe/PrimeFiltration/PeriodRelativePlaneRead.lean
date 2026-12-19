import PrimeFiltration.PeriodRelativePlaneCoordinates

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField
open scoped PRing

/-- Expand a vector from the relative plane coordinates into its two
absolute upper-field coordinate vectors. -/
def periodRelativePlaneRead {n m d : ℕ} (R : Matrix (Fin m) (Fin (d*n)) ℚ)
    (x : Fin (2*d) → Fin n → ℚ) : Fin 2 → Fin m → ℚ :=
  fun i => R *ᵥ fun a =>
    let j := finProdFinEquiv.symm a
    x (finProdFinEquiv (i,j.1)) j.2

theorem periodRelativePlaneRead_poly {Γ : Ctx} {n m d : Γ.ι → ℕ}
    {R : ∀ i, Matrix (Fin (m i)) (Fin (d i*n i)) ℚ}
    {x : ∀ i, Fin (2*d i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hR : Poly Γ R) (hx : Poly Γ x) :
    Poly Γ fun i => periodRelativePlaneRead (R i) (x i) := by
  let Ω := Γ.all fun _ => Fin 2
  let Δ := Ω.all fun i => Fin (d i.1*n i.1)
  have j : Poly Δ fun i => finProdFinEquiv.symm i.2.1 :=
    hn.toPoly.weaken.weaken.fin_prodEquiv_symm Poly.var
  have k : Poly Δ fun i => finProdFinEquiv (i.1.2.1,(finProdFinEquiv.symm i.2.1).1) :=
    hd.toPoly.weaken.weaken.fin_prodEquiv (Poly.var.weaken.mk j.fst)
  have v : Poly Ω fun i (a : Fin (d i.1*n i.1)) =>
      x i.1 (finProdFinEquiv (i.2.1,(finProdFinEquiv.symm a).1)) (finProdFinEquiv.symm a).2 :=
    Poly.lam (PolyEnum.fin (hd.un_mul hn)).weaken ((hx.weaken.weaken.app k).app j.snd)
  exact Poly.lam (PolyEnum.fin (Poly.un_const 2)) (Poly.mulVec (Poly.const (1 : ℚ)) hR.weaken v)

theorem periodRelativePlaneRead_spec {F L : Type} [Field F] [Field L]
    [Algebra ℚ F] [Algebra ℚ L] [Algebra F L] [IsScalarTower ℚ F L]
    {n m d : ℕ} (α : Basis (Fin n) ℚ F) (β : Basis (Fin m) ℚ L) (b : Basis (Fin d) F L)
    (rows : Fin (m*n) → Fin m → ℚ) (ids : Fin d → Fin m)
    (idSpec : ∀ j, b j = β (ids j))
    (rowSpec : ∀ j a, β.equivFun.symm (rows (finProdFinEquiv (j,a))) = (α a) • β j)
    (x : Fin (2*d) → Fin n → ℚ) :
    (fun j => β.equivFun.symm (periodRelativePlaneRead (periodRelativeFrame rows ids) x j)) =
      (periodRelativePlaneBasis b).equivFun.symm (fun j => α.equivFun.symm (x j)) := by
  classical
  let v := (periodRelativePlaneBasis b).equivFun.symm (fun j => α.equivFun.symm (x j))
  have repr (i : Fin 2) (k : Fin d) : b.repr (v i) k = α.equivFun.symm (x (finProdFinEquiv (i,k))) := by
    rw [← periodRelativePlaneBasis_coord b v i k]
    exact congrFun ((periodRelativePlaneBasis b).equivFun.apply_symm_apply _) _
  let c := (α.smulTower' b).reindex finProdFinEquiv
  have row (q : Fin (d*n)) (k : Fin m) :
      periodRelativeFrame rows ids k q = β.repr (c q) k := by
    obtain ⟨⟨a,z⟩,rfl⟩ := finProdFinEquiv.surjective q
    have e := congrFun (congrArg β.equivFun (rowSpec (ids a) z)) k
    simpa only [c,periodRelativeFrame,Matrix.of_apply,Basis.reindex_apply, Equiv.symm_apply_apply,
      Basis.smulTower'_apply, idSpec a, LinearEquiv.apply_symm_apply, Basis.equivFun_apply] using e
  have mat : periodRelativeFrame rows ids = LinearMap.toMatrix c β LinearMap.id := by
    ext k q
    rw [LinearMap.toMatrix_apply, LinearMap.id_apply,row]
  funext i
  unfold periodRelativePlaneRead
  rw [mat]
  have vec : (fun a : Fin (d*n) =>
      x (finProdFinEquiv (i,(finProdFinEquiv.symm a).1)) (finProdFinEquiv.symm a).2) =
      c.equivFun (v i) := by
    funext q
    obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective q
    simp only [Equiv.symm_apply_apply, c, Basis.equivFun_apply, Basis.repr_reindex_apply,
      Basis.smulTower'_repr, repr]
    exact (congrFun (α.equivFun.apply_symm_apply _) t).symm
  rw [vec]
  have e := LinearMap.toMatrix_mulVec_repr c β (LinearMap.id : L →ₗ[ℚ] L) (v i)
  change (LinearMap.toMatrix c β LinearMap.id) *ᵥ c.equivFun (v i) = β.equivFun (v i) at e
  rw [e, LinearEquiv.symm_apply_apply]

end PrimeFiltration.OneField
