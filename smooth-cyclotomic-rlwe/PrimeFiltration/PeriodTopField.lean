import PrimeFiltration.PeriodFieldFiltrationMap
import PrimeFiltration.PeriodTowerSemantics

namespace PrimeFiltration.OneField

open QL QL.P01 NumberField Module

variable {p n : ℕ} [Fact p.Prime]

noncomputable abbrev PeriodTopField (p n : ℕ) [Fact p.Prime] :=
  periodTowerField p (CyclotomicField p ℚ) n

noncomputable def periodTopBasis (hp : 2 < p) (dvd : n ∣ (p-1)/2) :
    Basis (Fin n) ℚ (PeriodTopField p n) := (periodCanonicalTowerPresentation hp dvd).choose

noncomputable def periodTopCells (hp : 2 < p) (dvd : n ∣ (p-1)/2) :
    Fin n → Finset (ZMod p) := (periodCanonicalTowerPresentation hp dvd).choose_spec.choose

theorem periodTopPresentation (hp : 2 < p) (dvd : n ∣ (p-1)/2) :
    IsPeriodPresentation (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ))
      (PeriodTopField p n) (periodTopBasis hp dvd) (periodTopCells hp dvd) :=
  (periodCanonicalTowerPresentation hp dvd).choose_spec.choose_spec.1

theorem periodTopPresentation_size (hp : 2 < p) (dvd : n ∣ (p-1)/2) (i : Fin n) :
    (periodTopCells hp dvd i).card = finrank (PeriodTopField p n) (CyclotomicField p ℚ) :=
  (periodCanonicalTowerPresentation hp dvd).choose_spec.choose_spec.2.1 i

theorem periodTopPresentation_cells (hp : 2 < p) (dvd : n ∣ (p-1)/2) :
    writeCells (periodTopCells hp dvd) = periodTowerCells p n :=
  (periodCanonicalTowerPresentation hp dvd).choose_spec.choose_spec.2.2

theorem periodTopField_totalReal (hp : 2 < p) (dvd : n ∣ (p-1)/2) :
    IsTotallyReal (PeriodTopField p n) := periodTowerField_totalReal hp _ dvd

/-- Choose the original field's presentation by transporting the fixed
canonical presentation along an equivalence respecting its primitive root. -/
theorem periodTopField_original {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hz : IsPrimitiveRoot ζ p)
    (hp : 2 < p) (F : IntermediateField ℚ K) [IsTotallyReal F]
    (dim : finrank ℚ F = n) :
    ∃ (dvd : n ∣ (p-1)/2) (e : F ≃ₐ[ℚ] PeriodTopField p n),
      IsPeriodPresentation ζ F ((periodTopBasis hp dvd).map e.symm.toLinearEquiv) (periodTopCells hp dvd) := by
  let K' := CyclotomicField p ℚ
  let ξ := IsCyclotomicExtension.zeta p ℚ K'
  let hξ := IsCyclotomicExtension.zeta_spec p ℚ K'
  obtain ⟨g,hg⟩ := periodCyclotomicEquiv hz hξ
  let mapped := F.map g.toAlgHom
  let h := F.equivMapOfInjective g.toAlgHom g.injective
  have dim' : finrank ℚ mapped = n := h.toLinearEquiv.finrank_eq.symm.trans dim
  have dvd : n ∣ (p-1)/2 := dim ▸ periodRealDegree_dvd hp F
  have even := even_iff_two_dvd.1 (Nat.Prime.even_sub_one Fact.out hp.ne')
  have dv : n ∣ p-1 := dvd.trans ⟨2,(Nat.div_mul_cancel even).symm⟩
  have incl : PeriodTopField p n ≤ mapped := periodTowerField_le_of_dvd mapped (dim'.symm ▸ dvd_rfl)
  have same : PeriodTopField p n = mapped := IntermediateField.eq_of_le_of_finrank_eq incl
    ((periodTowerField_degree dv).trans dim'.symm)
  let e : F ≃ₐ[ℚ] PeriodTopField p n := h.trans (IntermediateField.equivOfEq same.symm)
  let A := periodTopCells hp dvd
  let B := periodTopBasis hp dvd
  have H := periodTopPresentation hp dvd
  refine ⟨dvd,e,⟨H.1,H.2.1,H.2.2.1,?_⟩⟩
  intro i
  apply g.injective
  have eq : g (e.symm (B i) : K) = (B i : K') := by
    have hit := e.apply_symm_apply (B i)
    exact congrArg (fun x : PeriodTopField p n => (x : K')) hit
  rw [Basis.map_apply]
  change g (e.symm (B i) : K) = g (period ζ (A i))
  rw [eq]
  exact (H.2.2.2 i).trans (by unfold period; rw [map_sum]; simp only [map_pow,hg,A,K'])

end PrimeFiltration.OneField
