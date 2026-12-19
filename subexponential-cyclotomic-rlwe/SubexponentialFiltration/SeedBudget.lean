import SubexponentialFiltration.SplitProductRound

namespace SubexponentialFiltration

open QL PrimeFiltration RankOne

/-- A uniform rational allowance for rounding any of the three blocks.
The separate determinants of the selected line and its quotient enter
only through their upper degree bound. -/
def seedRoundAllowance (n m : ℕ) : ℕ :=
  2 * (320*(n*m)*n)^2 * periodRootLog n

theorem seedRoundTolerance_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {s : ℚ} (hs : 0 < s) {d : ℝ} {Y : ℚ}
    (bound : Real.exp d ≤ (Y : ℝ))
    (log : Real.log (s : ℝ) ≤ 2*d+1+
      2*Real.log (320*((n*m : ℕ) : ℝ)*n*√(periodRootLog n : ℝ))) :
    periodRootTolerance (n*m) n s ≤ (seedRoundAllowance n m : ℚ)*Y := by
  let C : ℝ := 320*((n*m : ℕ) : ℝ)*n*√(periodRootLog n : ℝ)
  have cpos : 0 < C := by
    dsimp [C,periodRootLog]
    positivity
  have half : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have exp : Real.exp (1/2 : ℝ) ≤ 2 := by
    simpa only [Real.exp_log (show (0 : ℝ) < 2 by norm_num)] using Real.exp_le_exp.mpr half
  have sqrt : √(s : ℝ) ≤ 2*Real.exp d*C := calc
    _ = Real.exp (Real.log (s : ℝ)/2) := by rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Rat.cast_pos.mpr hs)]; ring_nf
    _ ≤ Real.exp (1/2)*Real.exp d*C := by
      rw [← Real.exp_log cpos,← Real.exp_add,← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change Real.log (s : ℝ) ≤ 2*d+1+2*Real.log C at log
      linarith only [log]
    _ ≤ _ := by gcongr
  have tol := (periodRootTolerance_spec (n*m) n (Nat.mul_pos hn hm) hn hs).2.2
  change ((20*periodRootTolerance (n*m) n s : ℚ) : ℝ) ≤ C*√(s : ℝ) at tol
  have step : C*√(s : ℝ) ≤ 2*C^2*(Y : ℝ) := calc
    _ ≤ C*(2*Real.exp d*C) := mul_le_mul_of_nonneg_left sqrt cpos.le
    _ = 2*C^2*Real.exp d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity)
  have k : (seedRoundAllowance n m : ℝ) = 2*C^2 := by
    dsimp [seedRoundAllowance,C]
    push_cast
    simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast at tol ⊢
  rw [k]
  have nonneg := (Rat.cast_nonneg (K := ℝ)).mpr (periodRootTolerance_spec (n*m) n (Nat.mul_pos hn hm) hn hs).1.le
  nlinarith only [tol,step,nonneg]

end SubexponentialFiltration
