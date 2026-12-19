import PrimeFiltration.PeriodCalculusMaps
import PrimeFiltration.PeriodRectangularMetric

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Weyl Matrix Module NumberField

/-- Construct the metric in the enumerated rectangular tableau basis. -/
noncomputable def writtenRectangularMetric {n δ g m r : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (G : Matrix (Fin δ) (Fin δ) (Fin n → ℚ))
    (hg : g ≤ δ) (e : Fin r ≃ SST (m • ω δ g)) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  periodRectangularMetric T G
    (fun a => (Weyl.gam (m • ω δ g) ℚ (e a)).submatrix id (Fin.castLE hg))
    (((Weyl.flagY (m • ω δ g))⁻¹).submatrix e e) m

variable {p n δ g j r u : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- A written metric with the prescribed placewise interpretation is the
actual field-valued Gram matrix in the canonical pseudo-basis. -/
theorem writtenLatDataMetric_eq (x : WrittenLattice n δ) (U : LatData F (Fin δ))
    (hx : IsEncodingOf θ x U.lat) (v : Place F) :
    x.2.map θ.equivFun.symm = U.T := by
  apply Matrix.ext
  intro a b
  apply v.injective
  exact congrFun₂ ((hx.2.2 v).symm.trans (U.over v)) a b

variable [Part3.Apps] [Pow2Rule]

/-- Both metrics for the valid calculus are computed from the same source
Gram matrix in the written pseudo-basis. -/
theorem writtenCalculusMetrics_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v : Place F) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g)) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let C := Square.calculus U hg j
    ((writtenRectangularMetric T x.2 hg.2.le e).map θ.equivFun.symm =
      C.L.T.submatrix e e) ∧
    ((writtenRectangularMetric T x.2 hg.2.le f).map θ.equivFun.symm =
      C.L'.T.submatrix f f) := by
  dsimp only
  have H := writtenLatDataMetric_eq x U hx v
  constructor
  · have e' := periodRectangularMetric_eq hz pres size hg x.2 e
    simp only [H] at e'
    exact e'
  · have f' := periodRectangularMetric_eq hz pres size hg x.2 f
    simp only [H] at f'
    exact f'

end PrimeFiltration.OneField
