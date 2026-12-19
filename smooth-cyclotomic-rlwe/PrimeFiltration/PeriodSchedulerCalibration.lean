import PrimeFiltration.PeriodTowerPrimeBound
import PrimeFiltration.PeriodPolygonBound
import PrimeFiltration.PeriodSquareQuality
import PrimeFiltration.PeriodDeterminantUniformDescent

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Approx QL.Boot Real RankOne

/-- The error parameters use a polynomial in the written conductor and
physical degree. The degree-point and rounding computations still use the
physical degree. -/
def periodCalibrationBoost (p : ℕ) : ℕ := 2 ^ (4 * (periodTowerPrimeBound p)^2)

theorem periodCalibrationBoost_pos (p : ℕ) : 0 < periodCalibrationBoost p := Nat.two_pow_pos _

def periodCalibration (p n : ℕ) : ℕ := 2^20 * p * n^2 * periodCalibrationBoost p

theorem periodCalibration_base_le (p n : ℕ) : 2^20 * p * n^2 ≤ periodCalibration p n := by
  unfold periodCalibration
  exact Nat.le_mul_of_pos_right _ (periodCalibrationBoost_pos p)

theorem periodCalibration_pos {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    0 < periodCalibration p n := by
  exact (show 0 < 2^20 * p * n^2 by positivity).trans_le (periodCalibration_base_le p n)

private theorem periodRootLog_le (t : ℕ) (ht : 0 < t) :
    (periodRootLog t : ℝ) ≤ 21 * t := by
  have h : (20*t).log2 ≤ 20*t := Nat.log2_le_self _
  have h' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  unfold periodRootLog
  push_cast
  linarith [show ((20*t).log2 : ℝ) ≤ 20*t by exact_mod_cast h]

private theorem sqrt_periodRootLog_le (t : ℕ) (ht : 0 < t) :
    √(periodRootLog t : ℝ) ≤ 21 * t := by
  have h : (1 : ℝ) ≤ 21 * t := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  calc
    √(periodRootLog t : ℝ) ≤ √(21 * t) := Real.sqrt_le_sqrt (periodRootLog_le t ht)
    _ ≤ 21 * t := Real.sqrt_le_self_iff.2 (.inr h)

set_option maxHeartbeats 1300000 in
theorem periodSquareLoss_calibration {p n δ : ℕ} (hp : 0 < p) (hn : 0 < n) (ν : Shape δ) :
    log (periodSquareLoss p n ν) ≤ theta0 (periodCalibration p n) +
      zErr Const.Cz δ ν.cols := by
  let l := ν.cols
  let m := mRoot δ l
  let s : ℝ := 1 + l
  let N := periodCalibration p n
  have sl : 1 ≤ s := le_add_of_nonneg_right (Nat.cast_nonneg l)
  have spos := zero_lt_one.trans_le sl
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast periodCalibration_pos hp hn
  have Th := le_Theta0 hN hN
  have thPos : 0 < Theta0 N N := Theta0_pos hN hN
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have mpos : 0 < m := one_le_mRoot δ l
  have hm : (m : ℝ) ≤ 4 * s^(2*δ^2) := by
    unfold m mRoot
    push_cast
    rw [pow_mul]
    gcongr
    unfold s
    nlinarith [sq_nonneg (l : ℝ)]
  have dim : (dimV ν : ℝ) ≤ s^δ^2 := by
    have exp : δ * (δ - 1) / 2 ≤ δ^2 :=
      (Nat.div_le_self ..).trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
    unfold s l
    exact_mod_cast (dimV_le ν).trans (Nat.pow_le_pow_right (by positivity) exp)
  have paths : (Fintype.card (Path ν ν) : ℝ) ≤ s^δ^2 :=
    (by exact_mod_cast Path.card_le ν ν : (Fintype.card (Path ν ν) : ℝ) ≤ dimV ν).trans dim
  have err : periodQuadricErrorFactor p n m ≤ 16 * p * n * (21 * (n * (m : ℝ))) := by
    unfold periodQuadricErrorFactor
    gcongr
    simpa only [Nat.cast_mul] using sqrt_periodRootLog_le (n*m) (Nat.mul_pos hn mpos)
  have loss : periodSquareLoss p n ν ≤ Theta0 N N * s^(6*δ^2) := by
    calc
      _ ≤ 128 * s^δ^2 * (s^δ^2) * (16 * p * n * (21 * (n * (4 * s^(2*δ^2))))) *
          s^(2*δ^2) := by
        unfold periodSquareLoss
        gcongr
        · unfold periodQuadricErrorFactor; positivity
        · exact err.trans (by gcongr)
      _ = (172032 * (p : ℝ) * n^2) * s^(6*δ^2) := by
        rw [show 6*δ^2 = δ^2 + δ^2 + (2*δ^2) + (2*δ^2) by omega]
        repeat rw [pow_add]
        ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ Th
        refine le_trans ?_ (show (13 : ℝ) * (2^20*p*n^2 : ℕ) ≤ 13*N from
          mul_le_mul_of_nonneg_left (Nat.cast_le.2 (periodCalibration_base_le p n)) (by norm_num))
        push_cast
        nlinarith [show 0 ≤ (p : ℝ) * n^2 by positivity]
  calc
    _ ≤ log (Theta0 N N * s^(6*δ^2)) :=
      Real.log_le_log (periodSquareLoss_pos p n ν hp hn) loss
    _ = _ := by
      rw [log_mul thPos.ne' (pow_ne_zero _ spos.ne'), log_pow]
      norm_num [theta0, zErr, Const.Cz, N, s, l]

theorem periodDeterminantLoss_calibration {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    1 + 2 * log (320 * (p : ℝ) * n * √(periodRootLog n : ℝ)) ≤
      cphi (periodCalibration p n) := by
  let N := periodCalibration p n
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast periodCalibration_pos hp hn
  have hlog : (0 : ℝ) < periodRootLog n := by
    exact_mod_cast Nat.succ_pos (20*n).log2
  have positive : 0 < 320 * (p : ℝ) * n * √(periodRootLog n : ℝ) := by positivity
  have le : 320 * (p : ℝ) * n * √(periodRootLog n : ℝ) ≤ Theta0 N N := by
    calc
      _ ≤ 320 * (p : ℝ) * n * (21 * n) := by gcongr; exact sqrt_periodRootLog_le n hn
      _ ≤ 13 * N := by
        refine le_trans ?_ (show (13 : ℝ) * (2^20*p*n^2 : ℕ) ≤ 13*N from
          mul_le_mul_of_nonneg_left (Nat.cast_le.2 (periodCalibration_base_le p n)) (by norm_num))
        push_cast
        nlinarith [show 0 ≤ (p : ℝ) * n^2 by positivity]
      _ ≤ _ := le_Theta0 hN hN
  have log := Real.log_le_log positive le
  unfold cphi theta0
  linarith

end PrimeFiltration.OneField
