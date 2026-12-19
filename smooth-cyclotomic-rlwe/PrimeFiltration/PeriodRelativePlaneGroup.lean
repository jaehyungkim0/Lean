import PrimeFiltration.PeriodRelativePlaneCoordinates

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

private def periodRelativePlaneLinear {n m d : ℕ} (P : Matrix (Fin (d*n)) (Fin m) ℚ) :
    (Fin 2 → Fin m → ℚ) →ₗ[ℤ] (Fin (2*d) → Fin n → ℚ) where
  toFun := periodRelativePlaneWrite P
  map_add' x y := by
    funext j a
    simp only [periodRelativePlaneWrite, Pi.add_apply, Matrix.mulVec_add]
  map_smul' q x := by
    funext j a
    simp only [periodRelativePlaneWrite, RingHom.id_apply, Pi.smul_apply, Matrix.mulVec_smul]

/-- Use the same integer module in the lower-field restriction coordinates. -/
noncomputable def periodRelativePlaneGroup {n m d : ℕ}
    (P : Matrix (Fin (d*n)) (Fin m) ℚ) (x : WrittenLattice m 2) :
    Submodule ℤ (Fin (2*d) → Fin n → ℚ) :=
  (writtenLatticeCarrier x).map (periodRelativePlaneLinear P)

set_option maxHeartbeats 1200000 in
theorem periodRelativePlaneGroup_poly {Γ : Ctx} {d n m : Γ.ι → ℕ}
    {P : ∀ i, Matrix (Fin (d i*n i)) (Fin (m i)) ℚ} {x : ∀ i, WrittenLattice (m i) 2}
    (hd : PolyU Γ d) (hn : PolyU Γ n) (hm : PolyU Γ m) (hP : Poly Γ P) (hx : Poly Γ x) :
    Poly Γ fun i => periodRelativePlaneGroup (P i) (x i) := by
  let r : PolyU Γ fun _ => 2 := Poly.un_const 2
  let er := PolyEnum.fin r
  let en := PolyEnum.fin hn
  let em := PolyEnum.fin hm
  let ed := PolyEnum.fin (r.un_mul hd)
  have z1 : Poly Γ fun i => (0 : Fin 2 → Fin (m i) → ℚ) :=
    Poly.lam er (Poly.lam em.weaken (Poly.const 0))
  have z2 : Poly Γ fun i => (0 : Fin (2*d i) → Fin (n i) → ℚ) :=
    Poly.lam ed (Poly.lam en.weaken (Poly.const 0))
  exact Poly.zmap (f := fun i => periodRelativePlaneLinear (P i)) z2
    (writtenLatticeCarrier_poly hm r hx) (periodRelativePlaneWrite_poly hd.weaken hn.weaken hP.weaken Poly.var)
    (fun i => writtenLatticeCarrier_fg (x i)) z1

/-- Exact underlying group for the computed child restriction. -/
theorem periodRelativePlaneGroup_spec {F L : Type} [Field F] [Field L]
    [NumberField F] [NumberField L] [Algebra F L] [IsScalarTower ℚ F L]
    {n m d : ℕ} (α : Basis (Fin n) ℚ F) (β : Basis (Fin m) ℚ L) (b : Basis (Fin d) F L)
    (rows : Fin (m*n) → Fin m → ℚ) (ids : Fin d → Fin m)
    (idSpec : ∀ j, b j = β (ids j))
    (rowSpec : ∀ j a, β.equivFun.symm (rows (finProdFinEquiv (j,a))) = (α a) • β j)
    (x : WrittenLattice m 2) (M : HermitianLattice L (Fin 2)) (hx : IsEncodingOf β x M) :
    (periodRelativePlaneGroup (periodRelativeFrameInv rows ids) x).map
      (periodReadTableau α (Equiv.refl (Fin (2*d)))) =
      (resMod (periodRelativePlaneBasis b) M.carrierModule).restrictScalars ℤ := by
  let readUpper := periodReadTableau β (Equiv.refl (Fin 2))
  let readLower := periodReadTableau α (Equiv.refl (Fin (2*d)))
  let e := ((periodRelativePlaneBasis b).equivFun.toLinearMap).restrictScalars ℤ
  have eComp : readLower.comp (periodRelativePlaneLinear (periodRelativeFrameInv rows ids)) =
      e.comp readUpper := by
    apply LinearMap.ext
    intro x
    exact periodRelativePlaneWrite_spec α β b rows ids idSpec rowSpec x
  have top := writtenLatticeCarrier_map β (Equiv.refl (Fin 2)) x M
    (fun z => hx.2.1 z)
  change ((writtenLatticeCarrier x).map (periodRelativePlaneLinear (periodRelativeFrameInv rows ids))).map
    readLower = _
  rw [← Submodule.map_comp, eComp, Submodule.map_comp, top]
  rfl

end PrimeFiltration.OneField
