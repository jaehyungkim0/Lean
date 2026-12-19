import SubexponentialFiltration.ChartDegreeGap
import SubexponentialFiltration.ChartSystem
import SubexponentialFiltration.ResidueTracking

namespace SubexponentialFiltration

open QL Module NumberField

theorem residue_score_gap {p n : ℕ} (hp : 1 < p) (hn : 0 < n) {u w : ℝ}
    (hu : Real.log 2 ≤ u)
    (hw : w ≤ max 0 (u - Real.log (p : ℝ) / n)) :
    w + 1 / (32 * (n : ℝ)) < u := by
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := by positivity
  have loglarge : (1 : ℝ) / 2 ≤ Real.log (p : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ p by exact_mod_cast hp)
    linarith [Real.log_two_gt_d9]
  have a : (1 : ℝ) / (32 * n) < 1/2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have b : (1 : ℝ) / (32 * n) < Real.log (p : ℝ)/n := by
    rw [← div_div]
    exact div_lt_div_of_pos_right (by linarith only [loglarge]) n0
  have c : 0 + 1 / (32 * (n : ℝ)) < u := by linarith [Real.log_two_gt_d9]
  refine (add_le_add_left hw _).trans_lt ?_
  rcases le_total (u - Real.log (p : ℝ) / n) 0 with h | h
  · rwa [max_eq_left h]
  · rw [max_eq_right h]
    linarith only [b]

end SubexponentialFiltration
