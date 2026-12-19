import Mathlib.Tactic

/-! Coordinate rounding for one real place. The algorithm represents the
coefficient on the grid by the integer `gridNumerator Q c`. Ties round up. -/

namespace PrimeFiltration

def gridNumerator (Q : ℕ) (c : ℚ) : ℤ := ⌊Q * c + 1 / 2⌋

theorem gridNumerator_error (Q : ℕ) (c : ℚ) :
    |(gridNumerator Q c : ℚ) - Q * c| ≤ 1 / 2 := by
  unfold gridNumerator
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one ((Q : ℚ) * c + 1 / 2)],
    by linarith [Int.floor_le ((Q : ℚ) * c + 1 / 2)]⟩

/-- A centered coefficient produces an integer bounded solely by the grid
denominator, even if the original rational has an arbitrarily large denominator. -/
theorem gridNumerator_height {Q : ℕ} (hQ : 0 < Q) {c : ℚ} (hc : |c| ≤ 1 / 2) :
    |gridNumerator Q c| ≤ (Q : ℤ) := by
  have q : (1 : ℚ) ≤ Q := by exact_mod_cast hQ
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  obtain ⟨he₁, he₂⟩ := abs_le.mp (gridNumerator_error Q c)
  apply abs_le.mpr
  constructor
  · exact_mod_cast (show -(Q : ℚ) ≤ (gridNumerator Q c : ℚ) by
      linarith [mul_le_mul_of_nonneg_left hc₁ (by positivity : 0 ≤ (Q : ℚ))])
  · exact_mod_cast (show (gridNumerator Q c : ℚ) ≤ Q by
      linarith [mul_le_mul_of_nonneg_left hc₂ (by positivity : 0 ≤ (Q : ℚ))])

/-- Absolute error at a place whose basis row has sum of absolute values at
most `p`. The unrounded coefficients need no height assumption here. -/
theorem scaledPlaceError {n Q : ℕ} (hQ : 0 < Q) (c : Fin n → ℚ)
    (v : Fin n → ℝ) {r p : ℝ} (hr : 0 ≤ r)
    (row : ∑ i, |v i| ≤ p) (mesh : 16 * p * r ≤ Q) :
    |r * ∑ i, v i * ((gridNumerator Q (c i) : ℝ) / Q - (c i : ℝ))| ≤ 1 / 32 := by
  have q : (0 : ℝ) < Q := by exact_mod_cast hQ
  have err (i : Fin n) :
      |(gridNumerator Q (c i) : ℝ) / Q - (c i : ℝ)| ≤ (1 / 2) / Q := by
    rw [div_sub' q.ne', abs_div, abs_of_pos q, div_le_div_iff_of_pos_right q]
    have bound := (Rat.cast_le (K := ℝ)).mpr (gridNumerator_error Q (c i))
    simpa using bound
  rw [abs_mul, abs_of_nonneg hr]
  calc
    _ ≤ r * ∑ i, |v i| * ((1 / 2) / Q) := by
      apply mul_le_mul_of_nonneg_left _ hr
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (err i) (abs_nonneg _)
    _ ≤ r * (p * ((1 / 2) / Q)) := by
      rw [← Finset.sum_mul]
      gcongr
    _ ≤ 1 / 32 := by
      calc
        _ = (r * p / 2) / Q := by ring
        _ ≤ _ := (div_le_iff₀ q).mpr (by nlinarith)

private theorem shear_upper (a b x : ℝ) (hx : |x| ≤ 1 / 16) :
    (a + x * b)^2 + b^2 ≤ 3 / 2 * (a^2 + b^2) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have small : 0 ≤ 1 - 6 * x ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 16 - x) (by linarith : 0 ≤ 1 / 16 + x)]
  nlinarith [sq_nonneg (a - 2 * x * b), mul_nonneg small (sq_nonneg b)]

/-- Two-sided comparison in normalized shear coordinates. -/
theorem shearComparison (a b x : ℝ) (hx : |x| ≤ 1 / 16) :
    2 / 3 * (a^2 + b^2) ≤ (a + x*b)^2 + b^2 ∧
    (a + x*b)^2 + b^2 ≤ 3 / 2 * (a^2 + b^2) := by
  refine ⟨?_, shear_upper a b x hx⟩
  have back := shear_upper (a + x*b) b (-x) (by simpa using hx)
  rw [show a + x*b + -x*b = a by ring] at back
  linarith

/-- The squared norm used as the input of the rank-two oracle. -/
noncomputable def shearNorm (r t u v : ℝ) : ℝ := r * (u - t*v)^2 + v^2/r

/-- Rounding comparison directly in the original coordinates. -/
theorem shearNormComparison (r t t' u v : ℝ) (hr : 0 < r)
    (small : |r * (t-t')| ≤ 1 / 16) :
    2 / 3 * shearNorm r t u v ≤ shearNorm r t' u v ∧
    shearNorm r t' u v ≤ 3 / 2 * shearNorm r t u v := by
  have pair := shearComparison (u-t*v) (v/r) (r*(t-t')) small
  have coord : u-t*v + r*(t-t')*(v/r) = u-t'*v := by field_simp; ring
  rw [coord] at pair
  have norm (a : ℝ) : shearNorm r a u v = r*((u-a*v)^2 + (v/r)^2) := by
    unfold shearNorm
    field_simp
  rw [norm, norm]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left pair.1 hr.le]
  · linarith only [mul_le_mul_of_nonneg_left pair.2 hr.le]

end PrimeFiltration
