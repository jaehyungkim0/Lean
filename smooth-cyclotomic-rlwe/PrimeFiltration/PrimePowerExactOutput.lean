import PrimeFiltration.PrimePowerResidue
import PrimeFiltration.PrimePowerMultiplication
import PrimeFiltration.PeriodExactRawOutput

namespace PrimeFiltration

open QL QL.P01 QL.Approx Module NumberField OneField

variable {p a n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] {ζ : K}
    {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {cells : Fin n → Finset (ZMod (p ^ (a + 1)))}

/-- The polynomial written selector returns the exact canonical filtration
once the written candidates contain all terms of the original lattice. -/
theorem primePowerWrittenFiltration_of_candidates
    (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells)
    (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ)) (hx : IsEncodingOf θ x U)
    (W : List (WrittenSaturated θ U))
    (contains : ∀ Y, U.degree.IsTerm Y → Y ∈ chainOf WrittenSaturated.read W) :
    let T := primePowerMultiplicationTable (p ^ (a + 1)) (p ^ a)
      (fun i => (cells i).image ZMod.val)
    IsFiltrationOver θ x U (writtenPeriodFiltrationRaw T x (W.map Subtype.val)) := by
  intro T
  obtain ⟨B, hB⟩ := pres.2.1
  have hT : IsMultiplicationTable θ T := primePowerMultiplicationTable_eq root F θ cells pres
  rw [writtenPeriodFiltrationRaw_eq]
  exact writtenPeriodFiltration_spec_of_table hT (writtenPeriodDiscriminant_eq_of_table hT B hB)
    x U hx W contains

/-- At the checked tolerance, arbitrary approximate polygons for the
elementary modifications suffice for the polynomial exact selector. -/
theorem primePowerWrittenFiltration_of_modifications
    (odd : 2 < p) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells)
    (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ)) (hx : IsEncodingOf θ x U)
    (W : List (WrittenSaturated θ U)) :
    let q := primePowerResiduePrime root F
    ∀ (chains : ∀ S, Finset (U.modif q S).Saturated),
      (∀ S, S ≠ ⊥ → S ≠ ⊤ → ⊥ ∈ chains S ∧ ⊤ ∈ chains S ∧
        ∀ g ≤ U.rank,
          (U.modif q S).polygon g ≤ (U.modif q S).polygonOf (chains S) g +
            (3 / 16 : ℝ) * (periodExactTolerance n : ℚ)) →
      (∀ Y, U.IsCandidate q chains Y → Y ∈ chainOf WrittenSaturated.read W) →
      let T := primePowerMultiplicationTable (p ^ (a + 1)) (p ^ a)
        (fun i => (cells i).image ZMod.val)
      IsFiltrationOver θ x U (writtenPeriodFiltrationRaw T x (W.map Subtype.val)) := by
  intro q chains precision contains
  apply primePowerWrittenFiltration_of_candidates root pres x U hx W
  intro Y hY
  apply contains
  apply primePowerExact_isCandidate odd root F U chains _ Y hY
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  simpa only [dim] using precision

end PrimeFiltration
