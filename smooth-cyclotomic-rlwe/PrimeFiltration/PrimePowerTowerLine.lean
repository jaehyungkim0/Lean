import PrimeFiltration.PrimePowerRelativePlaneInput
import PrimeFiltration.PrimePowerModificationChain
import PrimeFiltration.PeriodTowerLineWritten

namespace PrimeFiltration

open QL Matrix Module NumberField OneField

noncomputable def primePowerInverse {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : Fin n → ℚ) : Fin n → ℚ :=
  (periodRegular T x)⁻¹ *ᵥ (fun i => (primePowerUnitRow T i : ℚ))

theorem primePowerInverse_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => primePowerInverse (T i) (x i) := by
  let en := PolyEnum.fin hn
  have row := primePowerUnitRow_poly hn hT
  have unit : Poly Γ fun i j => (primePowerUnitRow (T i) j : ℚ) :=
    Poly.lam en (row.weaken.app Poly.var).rat_intCast
  exact Poly.mulVec (Poly.const (1 : ℚ)) ((periodRegular_poly hT hx).matrix_inv) unit

theorem primePowerInverse_eq {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (x : Fin n → ℚ) (nonzero : x ≠ 0) :
    θ.equivFun.symm (primePowerInverse T x) = (θ.equivFun.symm x)⁻¹ := by
  have hx : θ.equivFun.symm x ≠ 0 := fun h =>
    nonzero (θ.equivFun.symm.injective (h.trans θ.equivFun.symm.map_zero.symm))
  let a := θ.equivFun.symm x
  have inv : (Algebra.leftMulMatrix θ a)⁻¹ = Algebra.leftMulMatrix θ a⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have one : (fun i => (primePowerUnitRow T i : ℚ)) = θ.equivFun 1 := by
    apply θ.equivFun.symm.injective
    rw [hOne, LinearEquiv.symm_apply_apply]
  rw [primePowerInverse, periodRegular_eq_of_table hT, inv, one]
  apply θ.equivFun.injective
  simp only [LinearEquiv.apply_symm_apply]
  have mul := Algebra.leftMulMatrix_mulVec_repr θ a⁻¹ (1 : F)
  change Algebra.leftMulMatrix θ a⁻¹ *ᵥ (θ.equivFun 1) = θ.equivFun (a⁻¹ * 1) at mul
  rwa [mul_one] at mul

/-- Return the normalized line using the inclusion and pullback coordinates. -/
noncomputable def primePowerTowerLineWrite {n m d : ℕ}
    (T : Fin m → Fin m → Fin m → ℚ) (U : Fin n → Fin n → Fin n → ℚ)
    (P : Matrix (Fin m) (Fin (d*n)) ℚ) (R : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ))
    (X : Submodule ℤ (Fin (2*d) → Fin n → ℚ)) : Fin m → ℚ :=
  let y := periodRelativePlaneRead P (periodFrameMap U R (periodTowerFirstVector X))
  periodProduct T (y 0) (primePowerInverse T (y 1))

theorem primePowerTowerLineWrite_poly {Γ : Ctx} {n m d : Γ.ι → ℕ}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {U : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {P : ∀ i, Matrix (Fin (m i)) (Fin (d i*n i)) ℚ}
    {R : ∀ i, Matrix (Fin (2*d i)) (Fin (2*d i)) (Fin (n i) → ℚ)}
    {X : ∀ i, Submodule ℤ (Fin (2*d i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d)
    (hT : Poly Γ T) (hU : Poly Γ U) (hP : Poly Γ P) (hR : Poly Γ R) (hX : Poly Γ X) :
    Poly Γ fun i => primePowerTowerLineWrite (T i) (U i) (P i) (R i) (X i) := by
  have y := periodRelativePlaneRead_poly hn hd hP
    (periodFrameMap_poly hn ((Poly.un_const 2).un_mul hd) hU hR (periodTowerFirstVector_poly hX))
  exact periodProduct_poly hT (y.app (Poly.const 0)) (primePowerInverse_poly hm hT (y.app (Poly.const 1)))

theorem primePowerTowerLineWrite_spec {n m d : ℕ}
    {K : Type} [Field K] [NumberField K] {F L : IntermediateField ℚ K}
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L} (incl : F ≤ L)
    {T : Fin m → Fin m → Fin m → ℚ} {U : Fin n → Fin n → Fin n → ℚ}
    {E : Matrix (Fin m) (Fin n) ℚ}
    (hT : IsMultiplicationTable β T) (hU : IsMultiplicationTable α U)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion incl (α j)) i)
    (hOne : β.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (ids : Fin d → Fin m) (R : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ))
    (X : Submodule ℤ (Fin (2*d) → Fin n → ℚ)) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    ∀ (b : Basis (Fin d) F L), (∀ j, b j = β (ids j)) →
      let P := periodRelativeFrame (periodRelativeBlocks T E) ids
      let x := periodReadTableau α (Equiv.refl _) (periodTowerFirstVector X)
      let y := (periodRelativePlaneBasis b).equivFun.symm (R.map α.equivFun.symm *ᵥ x)
      y 1 ≠ 0 → β.equivFun.symm (primePowerTowerLineWrite T U P R X) = y 0 / y 1 := by
  intro b sel P x y nonzero
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion incl)
  have rowSpec (j : Fin m) (a : Fin n) :
      β.equivFun.symm (periodRelativeBlocks T E (finProdFinEquiv (j,a))) = (α a) • β j := by
    rw [Algebra.smul_def]
    exact primePowerRelativeBlocks_spec incl hT hE j a
  let v := periodFrameMap U R (periodTowerFirstVector X)
  let w := periodRelativePlaneRead P v
  have vSpec : (fun i => α.equivFun.symm (v i)) = R.map α.equivFun.symm *ᵥ x :=
    periodFrameMap_decode_of_table hU R (periodTowerFirstVector X)
  have read := periodRelativePlaneRead_spec α β b (periodRelativeBlocks T E) ids sel rowSpec v
  change (fun j => β.equivFun.symm (w j)) =
    (periodRelativePlaneBasis b).equivFun.symm (fun j => α.equivFun.symm (v j)) at read
  rw [vSpec] at read
  have hn : w 1 ≠ 0 := by
    intro eq
    have h := congrFun read 1
    change β.equivFun.symm (w 1) = y 1 at h
    rw [eq, map_zero] at h
    exact nonzero h.symm
  change β.equivFun.symm (periodProduct T (w 0) (primePowerInverse T (w 1))) = _
  rw [decode_periodProduct_of_table hT, primePowerInverse_eq hT hOne _ hn,
    congrFun read 0, congrFun read 1, div_eq_mul_inv]

end PrimeFiltration
