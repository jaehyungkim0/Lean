import PrimeFiltration.PeriodImprovementOuterAttempts
import QL.Num.Round.Log
import QL.Num.Nat.Size

namespace PrimeFiltration.OneField

open QL Real

/-- The scheduler bounds the log ratio. This controls the integer descent
counter independently of the sizes of the rational representations. -/
theorem periodImprovementScaleMeasure_le_gap {s t : ℚ} {Θ : ℕ} {B : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hΘ : 1 ≤ Θ) (gap : log (s : ℝ) - log (t : ℝ) ≤ B) :
    periodImprovementScaleMeasure s ((Θ : ℚ)^22*t) ≤ ⌈2 * max 0 B⌉₊ + 1 := by
  let stop : ℚ := (Θ : ℚ)^22*t
  have bot : t ≤ stop := by
    change t ≤ (Θ : ℚ)^22*t
    exact le_mul_of_one_le_left ht.le (one_le_pow₀ (by exact_mod_cast hΘ))
  have stopPos : 0 < stop := ht.trans_le bot
  change ceilLog (s/stop) ≤ _
  by_cases h : s/stop ≤ 1
  · exact (ceilLog_le_iff.2 (by simpa using h) : ceilLog (s/stop) ≤ 0).trans (Nat.zero_le _)
  have ratio : 1 ≤ s/stop := (lt_of_not_ge h).le
  have l : log ((s/stop : ℚ) : ℝ) ≤ max 0 B := by
    rw [Rat.cast_div, log_div (Rat.cast_pos.2 hs).ne' (Rat.cast_pos.2 stopPos).ne']
    have hb : log (t : ℝ) ≤ log (stop : ℝ) :=
      log_le_log (Rat.cast_pos.2 ht) (Rat.cast_le.2 bot)
    exact (sub_le_sub_left hb _).trans (gap.trans (le_max_right ..))
  have den : 0 < log (2 : ℝ) := log_pos one_lt_two
  have top : logb 2 ((s/stop : ℚ) : ℝ) ≤ 2 * max 0 B := by
    rw [logb, div_le_iff₀ den]
    have e : (1 : ℝ) ≤ 2 * log 2 := by linarith [Real.log_two_gt_d9]
    calc
      _ ≤ max 0 B := l
      _ ≤ max 0 B * (2 * log 2) := le_mul_of_one_le_right (le_max_left ..) e
      _ = _ := by ring
  have up : logb 2 ((s/stop : ℚ) : ℝ) + 1 ≤ (⌈2 * max 0 B⌉₊ : ℝ) + 1 := by
    gcongr
    exact top.trans (Nat.le_ceil _)
  have bound := (ceilLog_rat_bounds ratio).2.trans_le up
  exact_mod_cast bound.le

theorem periodImprovementOuterAttempts_le_gap {s t : ℚ} {Θ : ℕ} {B : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hΘ : 1 ≤ Θ) (gap : log (s : ℝ) - log (t : ℝ) ≤ B) :
    periodImprovementOuterAttempts s ((Θ : ℚ)^22*t) ≤ ⌈2 * max 0 B⌉₊ + 5 := by
  have m := periodImprovementScaleMeasure_le_gap hs ht hΘ gap
  unfold periodImprovementOuterAttempts
  have h := Nat.size_le_self (periodImprovementScaleMeasure s ((Θ : ℚ)^22*t) + 1)
  omega

end PrimeFiltration.OneField
