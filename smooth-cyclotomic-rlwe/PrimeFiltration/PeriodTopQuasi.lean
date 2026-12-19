import PrimeFiltration.PeriodTopPhysicalBudget
import QL.Close.Format.Printed

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Boot Real
open scoped ENNReal

theorem periodTowerTime_mono {H H' B B' : ℕ} (hH : H ≤ H') (hB : B ≤ B') (e k : ℕ) :
    periodTowerTime H e k B ≤ periodTowerTime H' e k B' := by
  induction k generalizing B B' with
  | zero => exact Nat.mul_le_mul hH (Nat.pow_le_pow_left hB _)
  | succ k ih =>
    exact Nat.mul_le_mul (Nat.mul_le_mul hH (Nat.pow_le_pow_left hB _)) (Nat.add_le_add_left (ih hH) 1)

theorem periodTopDepth_le_roomSize (C a : ℕ) (x : PeriodTopHighInput) :
    x.1.stage ≤ (periodTopClosedRoom C a x).size := by
  have deg : 2^x.1.stage ≤ x.1.input.degreePred+1 := periodTowerDepth_pow_le (Nat.succ_pos _)
  have p : x.1.input.conductor ≤ periodTopClosedRoom C a x :=
    (le_max_left _ _).trans (le_max_left _ _)
  have cmp := (deg.trans ((periodTopHigh_degree_le x.1).trans p)).trans
    (Nat.lt_size_self (periodTopClosedRoom C a x)).le
  exact (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp cmp

theorem periodTopSamplingDim_le (C a : ℕ) (x : PeriodTopHighInput) :
    max (x.1.samplingDim x.2) (periodTopTowerShare C a x) ≤ periodTopClosedRoom C a x ^ 2 := by
  let d := x.1.input.rank
  let D := (periodSchedulerSetting (x.1.ok x.2)).D
  let W := periodTopClosedRoom C a x
  have nle : x.1.input.degreePred+1 ≤ W :=
    (periodTopHigh_degree_le x.1).trans ((le_max_left _ _).trans (le_max_left _ _))
  have pos : 0 < W := (Nat.succ_pos _).trans_le nle
  have V : (1+2*D)^(d*(d-1)/2) ≤ W := by
    have exponent : d * (d-1) / 2 ≤ d^2 :=
      (Nat.div_le_self ..).trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
    have bound : (1+2*D)^(d*(d-1)/2) ≤ room d (2*D) := by
      unfold room
      exact (Nat.pow_le_pow_right (by positivity) exponent).trans (Nat.pow_le_pow_left (by omega) _)
    exact bound.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  apply max_le
  · unfold PeriodTopInstance.samplingDim periodSchedulerSamplingRank
    rw [pow_two]
    exact Nat.mul_le_mul nle V
  · exact (le_max_right _ _).trans (Nat.le_self_pow (by decide) _)

theorem periodTopClosedFactor_le_quasi (C a e : ℕ) (x : PeriodTopHighInput) :
    (periodTopClosedFactor C a e x : ℝ≥0∞) ≤
      quasiR (4*(e+3)) (periodTopBudgetDegree C a x.1) := by
  let W := periodTopClosedRoom C a x
  let s := W.size
  have H : periodTopTowerShare C a x ≤ 2^s := (le_max_right _ _).trans (Nat.lt_size_self W).le
  have depth : x.1.stage ≤ s := periodTopDepth_le_roomSize C a x
  let j := 1+(s+(s*(e+1)+1)*s)
  have t : periodTopClosedFactor C a e x ≤ 2^j := by
    unfold periodTopClosedFactor j
    rw [pow_add 2 1, pow_one]
    simpa only [one_pow, Nat.reduceAdd] using
      (Nat.add_le_add_right (periodTowerTime_mono H (B := 1) le_rfl e x.1.stage) 1).trans
        (periodTowerTime_quadratic s e x.1.stage 1 depth)
  have n : periodTopBudgetDegree C a x.1 = 2^s := by
    unfold periodTopBudgetDegree periodTopBudgetRoom
    rw [dite_eq_left x.2]
  have two : (1/2:ℝ) ≤ log 2 := by
    have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at b
    linarith
  have jle : (j:ℝ) ≤ (((4*(e+3):ℕ):ℝ)) * log (2*(↑(2^s : ℕ):ℝ))^2 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_succ',log_pow]
    dsimp [j]
    push_cast
    have ln : (↑s+1)/2 ≤ ((↑s+1):ℝ)*log 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left two (show 0 ≤ (s:ℝ)+1 by positivity)]
    have sq := pow_le_pow_left₀ (show (0:ℝ) ≤ (↑s+1)/2 by positivity) ln 2
    have m := mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ 4*((e:ℝ)+3) by positivity)
    have poly : 1+(s:ℝ)+((s:ℝ)*((e:ℝ)+1)+1)*s ≤ 4*((e:ℝ)+3)*(((s:ℝ)+1)/2)^2 := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) e,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) e)]
    exact (by simpa only [add_assoc] using poly.trans m)
  rw [quasiR,n]
  refine (Nat.cast_le.2 t).trans ?_
  rw [← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast]
  exact ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_le (by norm_num) jle)

end PrimeFiltration.OneField
