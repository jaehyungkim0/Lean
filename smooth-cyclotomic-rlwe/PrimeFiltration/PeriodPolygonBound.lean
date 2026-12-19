import PrimeFiltration.PeriodPolygon
import QL.P01.Counts.Elementary.Numbers

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot Real Matrix Module NumberField
open scoped Part3.Apps

/-- The degree-point exponent uses the field degree `n`. The independent
calibration parameter `N` occurs only in the scheduler's error term. -/
noncomputable def periodPolygonExponent (n N δ M : ℕ) (Θ : ℚ)
    (P : List (ℕ × ℚ)) (a : ℚ) (g m : ℕ) : ℝ :=
  2 * m * heightAt n P g + (1 - 1 / (2 * tau δ)) * a * tg δ g * m +
    a * M / 2 + cErr Const.Cc N δ M - 22 * log Θ - 2

noncomputable instance instPeriodPolygonExponentApp [Part3.Apps] (n N δ M : ℕ) (Θ : ℚ)
    (P : List (ℕ × ℚ)) (a : ℚ) (g m : ℕ) :
    HasApp (periodPolygonExponent n N δ M Θ P a g m) := by
  unfold periodPolygonExponent heightAt cErr theta0 Theta0
  infer_instance

noncomputable def periodPolygonBound [Part3.Apps] [Pow2Rule] (n N δ M : ℕ) (Θ : ℚ)
    (P : List (ℕ × ℚ)) (a : ℚ) (g m : ℕ) : ℚ :=
  simeq (exp (periodPolygonExponent n N δ M Θ P a g m))

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

theorem periodPolygonBound_near [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℝ} {Θ : ℚ} (P : Setting Const.boot N δ η) (calibration : P.cQ = 22 * log Θ)
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (W : List (WrittenSaturated θ U.lat)) (a : ℚ) (g m : ℕ)
    (h₀ : ⊥ ∈ chainOf WrittenSaturated.read W)
    (h₁ : ⊤ ∈ chainOf WrittenSaturated.read W) (hg : g < δ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    Near (periodPolygonBound n N δ P.M Θ (writtenDegreeCorners T x.2 (W.map Subtype.val)) a g m)
      (exp (P.B (U.lat.degree.polygonOf (chainOf WrittenSaturated.read W)) a g m - P.cQ - 2)) := by
  intro T
  unfold periodPolygonBound
  have eq : periodPolygonExponent n N δ P.M Θ (writtenDegreeCorners T x.2 (W.map Subtype.val)) a g m =
      P.B (U.lat.degree.polygonOf (chainOf WrittenSaturated.read W)) a g m - P.cQ - 2 := by
    rw [periodPolygonExponent, writtenDegreePolygon_heightAt hz pres size x U hx W h₀ h₁ hg,
      calibration]
    rfl
  let y := periodPolygonExponent n N δ P.M Θ
    (writtenDegreeCorners T x.2 (W.map Subtype.val)) a g m
  have near : Near (simeq (exp y)) (exp y) := simeq_spec (exp_pos y)
  exact ⟨near.pow, (le_of_eq (congrArg exp eq).symm).trans near.le,
    near.le_four.trans_eq (congrArg (fun t => 4 * exp t) eq)⟩

end PrimeFiltration.OneField
