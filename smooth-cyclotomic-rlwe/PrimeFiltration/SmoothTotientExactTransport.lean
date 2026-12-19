import PrimeFiltration.PeriodFieldFiltrationMap
import PrimeFiltration.SmoothTotientFieldPortability

namespace PrimeFiltration

open QL QL.P01 NumberField NumberFields Module Matrix OneField

/-- Transport fractional ideals and Gram data under a number-field equivalence. -/
noncomputable def transportLatData {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
    {ι : Type} [Fintype ι] (e : F ≃ₐ[ℚ] E) (U : LatData F ι) : LatData E ι where
  ideal i := mapIdeal e (U.ideal i)
  ne i := mapIdeal_ne_zero e (U.ne i)
  T := U.T.map e
  pos v := by
    have eq : (U.T.map e).map v = U.T.map (periodPlaceEquiv e v) := rfl
    rw [eq]
    exact U.pos (periodPlaceEquiv e v)

theorem transportLatData_lat {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
    {ι : Type} [Fintype ι] (e : F ≃ₐ[ℚ] E) (U : LatData F ι) :
    (transportLatData e U).lat = periodTransportLattice e U.lat := by
  apply HermitianLattice.ext
  · ext x : 1
    change x ∈ (transportLatData e U).lat.carrierModule ↔ x ∈ periodTransportModule e U.lat.carrierModule
    rw [periodTransportModule_mem]
    change x ∈ (HermitianLattice.ofIdeals (fun i => mapIdeal e (U.ideal i)) _).carrierModule ↔
      (fun i => e.symm (x i)) ∈ (HermitianLattice.ofIdeals U.ideal U.h).carrierModule
    simp only [HermitianLattice.ofIdeals, mem_directSumOfIdeals, mem_mapIdeal]
  · apply Metric.ext
    funext v
    rfl

/-- The same written input and output certify the exact filtration after
transporting the field, including when the input is a recoded pseudo-basis. -/
theorem exactSolver_abides_transport {F E : Type}
    [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyReal E]
    {I : Interface} {n r : ℕ} (e : F ≃ₐ[ℚ] E) (θ : Basis (Fin n) ℚ F)
    (ans : AllowedAnswers I) (dom : I.Query → Prop)
    (solver : WrittenLattice n r → Alg I (List (List (List ℤ))))
    (spec : ∀ (V : LatData E (Fin r)) (w : WrittenLattice n r),
      IsEncodingOf (θ.map e.toLinearEquiv) w V.lat →
      (solver w).Abides ans dom (IsFiltrationOver (θ.map e.toLinearEquiv) w V.lat))
    (U : LatData F (Fin r)) (w : WrittenLattice n r) (enc : IsEncodingOf θ w U.lat) :
    (solver w).Abides ans dom (IsFiltrationOver θ w U.lat) := by
  have eq := transportLatData_lat e U
  have write := periodTransportEncoding e θ w enc
  rw [← eq] at write
  have h := spec (transportLatData e U) w write
  rw [eq] at h
  exact ⟨fun rows out => (periodTransportFiltration_iff e θ w U.lat rows).2 (h.sure rows out),h.asks⟩


theorem localization_basis_transport {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
    {n : ℕ} (e : F ≃ₐ[ℚ] E) (B : Basis (Fin n) ℤ (𝓞 E)) :
    let A := B.map (periodTransportIntegerEquiv e.symm).toAddEquiv.toIntLinearEquiv
    (A.localizationLocalization ℚ (nonZeroDivisors ℤ) F).map e.toLinearEquiv =
      B.localizationLocalization ℚ (nonZeroDivisors ℤ) E := by
  intro A
  apply DFunLike.ext
  intro j
  rw [Basis.map_apply, Basis.localizationLocalization_apply, Basis.localizationLocalization_apply]
  change e (e.symm (B j : E)) = (B j : E)
  exact e.apply_symm_apply _

end PrimeFiltration
