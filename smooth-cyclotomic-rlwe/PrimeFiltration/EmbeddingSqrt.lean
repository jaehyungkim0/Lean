import QL.Data.Real.Trig

namespace PrimeFiltration.OneField
open QL

private theorem sqrt_error_sq {a b : ℝ} (hb : 0 ≤ b) :
    |√a - √b| ^ 2 ≤ |a - b| := by
  rcases le_or_gt a 0 with ha | ha
  · rw [Real.sqrt_eq_zero_of_nonpos ha, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt hb, abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
    linarith
  rcases le_or_gt a b with le | lt
  · have root := Real.sqrt_le_sqrt le
    rw [abs_of_nonpos (sub_nonpos.mpr root), abs_of_nonpos (sub_nonpos.mpr le)]
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr root)]
  · have root := Real.sqrt_le_sqrt lt.le
    rw [abs_of_nonneg (sub_nonneg.mpr root), abs_of_nonneg (sub_nonneg.mpr lt.le)]
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb,
      mul_nonneg (Real.sqrt_nonneg b) (sub_nonneg.mpr root)]

/-- An approximate pivot may be negative due to numerical error. Squaring the
requested precision for the pivot gives a uniform square-root error even at zero. -/
theorem sqrtQ_place_error (k : ℕ) (a : ℚ) {pivot e : ℝ} (hp : 0 ≤ pivot) (he : 0 ≤ e)
    (err : |(a : ℝ) - pivot| ≤ e^2) :
    |(sqrtQ k a : ℝ) - √pivot| ≤ (2⁻¹ : ℝ)^k + e := by
  have roots := le_of_sq_le_sq ((sqrt_error_sq hp).trans err) he
  exact (abs_sub_le _ _ _).trans (add_le_add (abs_sqrtQ_sub_le k a) roots)

/-- One coefficient of a square-root-weighted factor at a real place. -/
noncomputable def writePlaceFactor (k : ℕ) (a u : ℚ) : ℚ := sqrtQ k a * u

theorem writePlaceFactor_poly {Γ : Ctx} {k : Γ.ι → ℕ} {a u : Γ.ι → ℚ}
    (hk : PolyU Γ k) (ha : Poly Γ a) (hu : Poly Γ u) :
    Poly Γ fun i => writePlaceFactor (k i) (a i) (u i) := by
  unfold writePlaceFactor
  have root := Poly.sqrtQ hk ha
  poly

theorem writePlaceFactor_error (k : ℕ) (a u : ℚ) {pivot exactU e d M : ℝ}
    (hp : 0 ≤ pivot) (he : 0 ≤ e)
    (pivotErr : |(a : ℝ) - pivot| ≤ e^2) (vecErr : |(u : ℝ) - exactU| ≤ d)
    (vecBound : |(u : ℝ)| ≤ M) :
    |(writePlaceFactor k a u : ℝ) - √pivot * exactU| ≤
      ((2⁻¹ : ℝ)^k + e) * M + √pivot * d := by
  rw [writePlaceFactor, Rat.cast_mul, show (sqrtQ k a : ℝ) * u - √pivot * exactU =
    ((sqrtQ k a : ℝ) - √pivot) * u + √pivot * ((u : ℝ) - exactU) by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (sqrtQ_place_error k a hp he pivotErr) vecBound (abs_nonneg _) (by positivity)
  · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left vecErr (Real.sqrt_nonneg _)

end PrimeFiltration.OneField
