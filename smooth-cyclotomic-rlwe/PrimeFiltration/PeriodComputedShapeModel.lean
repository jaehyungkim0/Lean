import PrimeFiltration.PeriodShapeModel
import PrimeFiltration.PeriodPolygonBound
import PrimeFiltration.PeriodSchedulerWeights

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Weyl Matrix Module NumberField

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

/-- A scheduler over the encoded lattice, with computed polygon bounds and
the weights of the written descent. The setting calibrates the requested loss. -/
noncomputable def periodComputedShapeModel [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℝ} {Θ : ℚ} (P : Setting Const.boot N δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :=
  let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
  periodShapeModel P hz pres size realField U x hx v₀
    (fun W => writtenDegreeCorners T x.2 (W.map Subtype.val))
    (periodPolygonBound n N δ P.M Θ) (periodSchedulerWeight δ)
    (fun _ _ => periodSchedulerWeight_spec)
    (fun W a g m h₀ h₁ hg => periodPolygonBound_near P calibration hz pres size x U hx W a g m h₀ h₁ hg)

end PrimeFiltration.OneField
