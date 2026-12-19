import SubexponentialFiltration.BinarySchedule

namespace SubexponentialFiltration

open Real

theorem valueSchedule_exact {n P A j₀ : ℕ} (hj₀ : 1 ≤ j₀) (j : ℕ) (hj : 1 ≤ j) :
    binarySchedule A (valueRatio P A n j₀) j =
      (4*(A : ℚ)^2)*(1600*(P : ℚ)^5*(A : ℚ)^2)^(min j j₀-1)*
        (1+1/(200*(n : ℚ)))^(j-j₀) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases zj : j = 0
    · subst j
      simp [binarySchedule,Nat.min_eq_left hj₀,Nat.sub_eq_zero_of_le hj₀]
    have jpos : 1 ≤ j := by omega
    have eq : binarySchedule A (valueRatio P A n j₀) (j+1) =
        valueRatio P A n j₀ (j+1)*binarySchedule A (valueRatio P A n j₀) j := by
      cases j
      · contradiction
      · rfl
    rw [eq,ih jpos]
    unfold valueRatio
    by_cases h : j+1 ≤ j₀
    · rw [ite_eq_left h, Nat.min_eq_left h, Nat.min_eq_left (show j ≤ j₀ by omega),
        show j+1-1 = (j-1)+1 by omega]
      simp only [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (show j ≤ j₀ by omega),pow_zero,mul_one]
      let H : ℚ := 1600*(P : ℚ)^5*(A : ℚ)^2
      let B : ℚ := 4*(A : ℚ)^2
      change H*(B*H^(j-1)) = B*H^((j-1)+1)
      rw [pow_succ H]
      ring
    · rw [ite_eq_right h,Nat.min_eq_right (show j₀ ≤ j+1 by omega),
        Nat.min_eq_right (show j₀ ≤ j by omega),show j+1-j₀ = (j-j₀)+1 by omega,pow_succ]
      ring

/-- The upper scale of the value schedule contributes at most (1/(128n))
to a line degree at the final even tensor power. This bound retains the
full initial segment rather than dropping it from the arithmetic. -/
theorem valueSchedule_precision {n P A j₀ J : ℕ}
    (hn : 0 < n) (hP : 0 < P) (hA : 0 < A) (hj₀ : 1 ≤ j₀) (hj : j₀ ≤ J)
    (budget : (j₀ : ℝ)*Real.log (1600*(P : ℝ)^5*(A : ℝ)^2) ≤ (J : ℝ)/(50*n)) :
    Real.log (binarySchedule A (valueRatio P A n j₀) J : ℝ)/(2*((2*J : ℕ) : ℝ)) ≤ 1/(128*n) := by
  let H := 1600*(P : ℝ)^5*(A : ℝ)^2
  let c := 1/(200*(n : ℝ))
  have pos : 0 < H := by dsimp [H]; positivity
  have cp : 0 < c := by dsimp [c]; positivity
  have ap : (0 : ℝ) < 4*(A : ℝ)^2 := by positivity
  have ale : (4 : ℝ)*(A : ℝ)^2 ≤ H := by
    dsimp only [H]
    have p1 : (1 : ℝ) ≤ (P : ℝ)^5 := one_le_pow₀ (by exact_mod_cast Nat.succ_le_iff.mpr hP)
    exact mul_le_mul_of_nonneg_right (by linarith only [p1]) (by positivity)
  have logs : Real.log (binarySchedule A (valueRatio P A n j₀) J : ℝ) =
      Real.log (4*(A : ℝ)^2) + (j₀-1 : ℕ)*Real.log H + (J-j₀ : ℕ)*Real.log (1+c) := by
    rw [valueSchedule_exact hj₀ J (hj₀.trans hj),Nat.min_eq_right hj]
    push_cast
    change Real.log (4*(A : ℝ)^2 * H^(j₀-1) * (1+c)^(J-j₀)) = _
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul ap.ne' (by positivity),Real.log_pow,Real.log_pow]
  have head : Real.log (4*(A : ℝ)^2)+(j₀-1 : ℕ)*Real.log H ≤ (j₀ : ℝ)*Real.log H := by
    have h := Real.log_le_log ap ale
    rw [Nat.cast_sub hj₀]
    push_cast
    linarith only [h]
  have tail : (J-j₀ : ℕ)*Real.log (1+c) ≤ (J : ℝ)*c := by
    have le := Real.log_le_sub_one_of_pos (show 0 < 1+c by positivity)
    refine mul_le_mul (by exact_mod_cast Nat.sub_le J j₀) (by linarith only [le]) ?_ (by positivity)
    exact Real.log_nonneg (le_add_of_nonneg_right cp.le)
  have rate : Real.log (binarySchedule A (valueRatio P A n j₀) J : ℝ) ≤
      (J : ℝ)/(50*n)+(J : ℝ)*c := by rw [logs]; linarith only [head,tail,budget]
  have Jpos : 0 < J := by omega
  have denom : (0 : ℝ) < 2*((2*J : ℕ) : ℝ) := by positivity
  apply (div_le_iff₀ denom).2
  refine rate.trans ?_
  dsimp [c]
  push_cast
  field_simp
  nlinarith only [Nat.cast_nonneg (α := ℝ) J]

end SubexponentialFiltration
