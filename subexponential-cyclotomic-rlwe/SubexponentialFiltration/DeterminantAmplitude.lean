import SubexponentialFiltration.DeterminantTable
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField RankOne Real

/-- A uniform polynomial amplitude bound, independent of the tensor power
and the encoded metric of the nonpositive-degree plane. -/
def determinantAmplitude (n m : ℕ) : ℕ := 2^20*(n*m+1)^4

theorem determinantAmplitude_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    1+2*Real.log (320*((n*m : ℕ) : ℝ)*n*√(periodRootLog n : ℝ)) ≤
      Real.log ((determinantAmplitude n m : ℝ)^2) := by
  let d := (n : ℝ)*m+1
  let s := 320*((n*m : ℕ) : ℝ)*n*√(periodRootLog n : ℝ)
  have nOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have mOne : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have np : (n : ℝ) ≤ d := by
    have h := mul_le_mul_of_nonneg_left mOne (Nat.cast_nonneg (α := ℝ) n)
    dsimp [d]
    linarith only [h]
  have dOne : 1 ≤ d := by dsimp [d]; linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) m)]
  have rootlog : (periodRootLog n : ℝ) ≤ 21*(n : ℝ) := by
    have h : (20*n).log2 ≤ 20*n := Nat.log2_le_self _
    unfold periodRootLog
    have hR : ((20*n).log2 : ℝ) ≤ ((20*n : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hR ⊢
    linarith only [hR,nOne]
  have r : √(periodRootLog n : ℝ) ≤ 21*(n : ℝ) := by
    exact (Real.sqrt_le_sqrt rootlog).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith only [nOne])))
  have sPos : 0 < s := by unfold s periodRootLog; positivity
  have sBound : s ≤ (6720 : ℝ)*d^3 := by
    unfold s
    push_cast
    calc
      _ ≤ 320*d*(d : ℝ)*(21*d) := by
        have nd : (n : ℝ)*m ≤ d := by dsimp [d]; linarith
        have rd := r.trans (mul_le_mul_of_nonneg_left np (by norm_num : (0 : ℝ) ≤ 21))
        gcongr
      _ = _ := by ring
  have ex : Real.exp (1/2 : ℝ) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans Real.exp_one_lt_three.le
  have amp : Real.exp (1/2 : ℝ)*s ≤ (determinantAmplitude n m : ℝ) := by
    calc
      _ ≤ 3*(6720*d^3) := mul_le_mul ex sBound sPos.le (by norm_num)
      _ ≤ (2 : ℝ)^20*d^4 := by
        have pp : d^3 ≤ d^4 := pow_le_pow_right₀ dOne (by decide)
        calc
          _ = (20160 : ℝ)*d^3 := by ring
          _ ≤ (2 : ℝ)^20*d^4 := mul_le_mul (by norm_num) pp (by positivity) (by positivity)
      _ = _ := by unfold determinantAmplitude d; push_cast; norm_num
  have log := Real.log_le_log (mul_pos (Real.exp_pos _) sPos) amp
  rw [Real.log_mul (Real.exp_pos _).ne' sPos.ne',Real.log_exp] at log
  rw [Real.log_pow]
  change 1+2*Real.log s ≤ _
  norm_num only [Nat.cast_ofNat]
  linarith only [log]

theorem determinantAmplitude_scale {n m : ℕ} {s : ℚ} (hn : 0 < n) (hm : 0 < m)
    (hs : 0 < s)
    (logBound : Real.log (s : ℝ) ≤ 1+2*Real.log
      (320*((n*m : ℕ) : ℝ)*n*√(periodRootLog n : ℝ))) :
    (s : ℝ) ≤ (determinantAmplitude n m : ℝ)^2 := by
  have p : (0 : ℝ) < determinantAmplitude n m := by unfold determinantAmplitude; positivity
  exact (Real.log_le_log_iff (Rat.cast_pos.mpr hs) (sq_pos_of_pos p)).mp
    (logBound.trans (determinantAmplitude_bound hn hm))

end SubexponentialFiltration
