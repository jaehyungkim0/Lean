import SubexponentialFiltration.BinarySchedule
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SubexponentialFiltration

open Real

/-- The accumulated factorial gain in the even powers, in the form used
to initialize the decreasing sweep. -/
theorem gainSchedule_pointwise {A P j : ℕ} (hA : 0 < A) (hP : 0 < P) (hj : 0 < j) :
    (binarySchedule A (gainRatio P A) j : ℝ) ≤
      (3200*(P : ℝ)^5*(A : ℝ)^2/√(2*(j : ℝ)))^j := by
  let S := (binarySchedule A (gainRatio P A) j : ℝ)
  let C := 1600*(P : ℝ)^5*(A : ℝ)^2
  have hs : 0 ≤ S := Rat.cast_nonneg.mpr (binarySchedule_pos hA (fun k _ => by
    have p : 0 < binaryAspectMultiplier (2*k) := by unfold binaryAspectMultiplier; positivity
    unfold gainRatio
    positivity) j).le
  have fact : S^2*((2:ℝ)^j*(j.factorial : ℝ)) ≤ (C^2)^j :=
    gainSchedule_factorial hA hP j
  have hfac : ((j : ℝ)/2)^j ≤ (2:ℝ)^j*j.factorial := by
    have lower : ((j : ℝ)/4)^j ≤ (j.factorial : ℝ) := by
      have h := Real.pow_div_factorial_le_exp (j : ℝ) (by positivity) j
      have hh := (div_le_iff₀ (show 0 < (j.factorial : ℝ) by positivity)).mp h
      have hexp : Real.exp (j : ℝ) ≤ (4 : ℝ)^j := by
        rw [show Real.exp (j : ℝ) = Real.exp 1 ^ j by simpa only [mul_one] using Real.exp_nat_mul 1 j]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
      rw [div_pow]
      have ub : Real.exp (j : ℝ) * (j.factorial : ℝ) ≤ (j.factorial : ℝ) * 4^j :=
        (mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ (j.factorial : ℝ))).trans_eq
          (mul_comm _ _)
      exact (div_le_iff₀ (by positivity)).mpr (hh.trans ub)
    calc
      _ = (2:ℝ)^j*((j : ℝ)/4)^j := by rw [← mul_pow]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)
  have root : (0 : ℝ) < √(2*(j : ℝ))/2 := by positivity
  have sq : (S*(√(2*(j : ℝ))/2)^j)^2 ≤ (C^j)^2 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul, div_pow, Real.sq_sqrt (by positivity)]
    rw [← pow_mul C, Nat.mul_comm j 2, pow_mul]
    have h : (2*(j : ℝ)/2^2)^j ≤ (2:ℝ)^j*j.factorial := by
      convert hfac using 2
      ring
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg S)).trans fact
  have h := le_of_sq_le_sq sq (by positivity : 0 ≤ C^j)
  have fin : S ≤ (C/(√(2*(j : ℝ))/2))^j := by
    rw [div_pow]
    exact (le_div_iff₀ (pow_pos root _)).mpr h
  simpa only [C,div_div_eq_mul_div, show 1600*(P : ℝ)^5*(A : ℝ)^2*2 =
    3200*(P : ℝ)^5*(A : ℝ)^2 by ring] using fin

/-- A dyadic Z chosen above the common normalized root bounds the
larger ascending degrees at the start of descent. -/
theorem gainSchedule_upperHalf {A P j J : ℕ} (hA : 0 < A) (hP : 0 < P) (hj : 0 < j)
    (large : J ≤ 2*j) {Z : ℝ} (Zge : 3200*(P : ℝ)^5*(A : ℝ)^2/√(J : ℝ) ≤ Z^2) (hJ : 0 < J) :
    (binarySchedule A (gainRatio P A) j : ℝ) ≤ Z^(2*j) := by
  refine (gainSchedule_pointwise hA hP hj).trans ?_
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (by exact_mod_cast large))).trans Zge

end SubexponentialFiltration
