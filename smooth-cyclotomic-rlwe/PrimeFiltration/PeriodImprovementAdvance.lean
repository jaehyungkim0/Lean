import PrimeFiltration.PeriodImprovementNormalize
import PrimeFiltration.PeriodImprovementEndpointTest
import PrimeFiltration.PeriodBoundedRankDescent

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix

abbrev WrittenNormalizedMajorant (n r : ℕ) :=
  WrittenCovariance (n := n) (r := r) × WrittenCovariance (n := n) (r := r) × ℚ

abbrev WrittenImprovementResult (n r : ℕ) :=
  WrittenNormalizedMajorant n r ⊕ (Fin r → Fin n → ℚ)

abbrev WrittenImprovementState (n r : ℕ) := Submodule ℤ (Fin r → Fin n → ℚ)

/-- Continue only at strictly smaller rank above one. At rank one, test
the cut and return its canonical row when the endpoint passes. -/
noncomputable def writtenImprovementAdvance {n r δ g j : ℕ}
    {hg : g ∈ Set.Ioo 0 δ} (p Θ : ℕ) (cells : List (List ℕ))
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (T : WrittenCovariance (n := n) (r := r)) (s degree : ℚ) (X : WrittenImprovementState n r) :
    WrittenImprovementTrialResult n r → Option (WrittenImprovementState n r ⊕ WrittenImprovementResult n r)
  | .inl c =>
      let table := periodMultiplicationTable p (readPeriodCells n cells)
      some (.inr (.inl (writtenImprovementNormalize p table T (s/(Θ : ℚ)^2) c)))
  | .inr Y =>
      if n < Module.finrank ℤ Y ∧ Module.finrank ℤ Y < Module.finrank ℤ X then some (.inl Y)
      else (writtenImprovementEndpointTest (hg := hg) e
        (periodMultiplicationTable p (readPeriodCells n cells)) T Y degree).map (fun y => .inr (.inr y))

/-- The local trial followed by exact normalization or endpoint checking. -/
noncomputable def writtenImprovementAdvanceTrial {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    {hg : g ∈ Set.Ioo 0 δ} (p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementState n r ⊕ WrittenImprovementResult n r)) :=
  (writtenImprovementTrial p Θ cells x e f a₀ s q G χ X).andThen fun o =>
    Alg.step [] (writtenImprovementAdvance (hg := hg) p Θ cells e T s degree X o)

/-- Bounded improvement search on the exact written cut state. -/
noncomputable def writtenImprovementSearch {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    {hg : g ∈ Set.Ioo 0 δ} (attempts : ℕ) (p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementResult n r)) :=
  periodBoundedRankDescent attempts (writtenImprovementAdvanceTrial (hg := hg) p Θ cells x e f a₀ s degree T q G χ)
    X

end PrimeFiltration.OneField
