import PrimeFiltration.SmoothTotientInputSize
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

namespace SubexponentialFiltration

/-- Adjoining the fourth root of unity used by the verified Hermitian
preprocessor increases the ambient degree by at most a factor of two. -/
theorem hermitian_ambient_degree (M : ℕ) :
    (M.lcm 4).totient ≤ 2 * M.totient := by
  rcases eq_or_ne M 0 with rfl | hM
  · decide
  have hpos := Nat.pos_of_ne_zero hM
  by_cases hfour : 4 ∣ M
  · have hdvd : M.lcm 4 ∣ M := Nat.lcm_dvd (dvd_refl M) hfour
    exact (Nat.le_of_dvd (Nat.totient_pos.mpr hpos) (Nat.totient_dvd_of_dvd hdvd)).trans (by omega)
  · by_cases htwo : 2 ∣ M
    · have h4 : 4 ∣ 2 * M := by
        obtain ⟨a, rfl⟩ := htwo
        exact ⟨a, by ring⟩
      have hdvd : M.lcm 4 ∣ 2 * M := Nat.lcm_dvd (dvd_mul_left M 2) h4
      exact (Nat.le_of_dvd (Nat.totient_pos.mpr (by positivity))
        (Nat.totient_dvd_of_dvd hdvd)).trans_eq (Nat.totient_mul_of_prime_of_dvd Nat.prime_two htwo)
    · have hdvd : M.lcm 4 ∣ 4 * M := Nat.lcm_dvd (dvd_mul_left M 4) (dvd_mul_right 4 M)
      have hval : (4 * M).totient = 2 * M.totient := by
        rw [show 4 * M = 2 * (2 * M) by ring,
          Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 M),
          Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two htwo]
        simp
      exact (Nat.le_of_dvd (Nat.totient_pos.mpr (by positivity))
        (Nat.totient_dvd_of_dvd hdvd)).trans_eq hval

/-- The separate analytic exponents stay within fixed factors after a
constant-factor enlargement from `n` to at most `2*n`. -/
theorem enlarged_ambient_exponents {n d : ℝ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hle : d ≤ 2 * n) :
    Real.sqrt (d * Real.log (2 * d)) ≤ 2 * Real.sqrt (n * Real.log (2 * n)) ∧
      Real.log (2 * d) ^ 2 ≤ 4 * Real.log (2 * n) ^ 2 := by
  have hn₀ : 0 ≤ n := by linarith
  have hd₀ : 0 ≤ d := by linarith
  have hdlog : 0 ≤ Real.log (2 * d) := Real.log_nonneg (by linarith)
  have hnlog : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 * d) ≤ 2 * Real.log (2 * n) := by
    rw [two_mul (Real.log (2 * n)), ← Real.log_mul (by positivity : 2 * n ≠ 0) (by positivity)]
    apply Real.log_le_log (by positivity)
    nlinarith [mul_nonneg hn₀ (show 0 ≤ n - 1 by linarith)]
  constructor
  · have hs := Real.sqrt_le_sqrt (mul_le_mul hle hlog hdlog (by positivity : 0 ≤ 2 * n))
    have he : 2 * n * (2 * Real.log (2 * n)) = 4 * (n * Real.log (2 * n)) := by ring
    rw [he, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hs
    rw [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hs
    exact hs
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (show 0 ≤ 2 * Real.log (2 * n) + Real.log (2 * d) by positivity)]

end SubexponentialFiltration
