import PrimeFiltration.PeriodTowerThreshold
import PrimeFiltration.PeriodTowerRoom
import PrimeFiltration.PeriodDyadicScaleForm
import QL.P01.Numbers.Near

namespace PrimeFiltration.OneField

open QL QL.P01 QL.RankTwo QL.Approx QL.Boot Module NumberField

/-- A single rational quality across the tower. The exponent on the
conductor accounts for the calibrated one-field error terms. -/
def periodTowerQuality (p b : ℕ) : ℕ :=
  2^224 * p^40 * 2^(352*b^2)

theorem periodTowerQuality_poly {Γ : Ctx} {p b : Γ.ι → ℕ} (hp : Poly Γ p) (hb : PolyU Γ b) :
    Poly Γ fun i => periodTowerQuality (p i) (b i) := by
  have exponent := (Poly.un_const 352).un_mul (Poly.un_pow hb 2)
  exact ((Poly.const (2^224 : ℕ)).nat_mul (hp.nat_pow (Poly.un_const 40))).nat_mul
    ((Poly.const 2).nat_pow exponent)

private theorem periodLog_two_lower : (1/2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

private theorem periodLog_calibration {p n : ℕ} (hp : 0 < p) (hn : 0 < n) (np : n ≤ p) :
    theta0 (periodCalibration p n) ≤ 3 + 42 * Real.log 2 + 6 * Real.log (p : ℝ) +
      8 * (periodTowerPrimeBound p : ℝ)^2 * Real.log 2 := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have nle : Real.log (n : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log n0 (by exact_mod_cast np)
  have θ := theta0_le (periodCalibration_pos hp hn)
  rw [periodCalibration_log hp hn] at θ
  linarith only [θ,nle]


/-- The scale of the doubled relative lift fits one quality for every step
with relative degree at most b, given the low first-slope test. -/
theorem periodTowerQuality_covers {p n d b : ℕ} (hp : 2 < p) (hn : 0 < n)
    (np : n ≤ p) (d0 : 0 < d) (db : d ≤ b) (pbound : periodTowerPrimeBound p ≤ b) {x a : ℝ} (x0 : 0 < x) (a0 : 0 < a)
    (scale : Real.log a ≤ 2*(Real.log x/2 + 4*Real.log (2*(p : ℝ))) +
      1 + 4*theta0 (periodCalibration p n) + Const.boot.Cc * (2*(d : ℝ))^2) :
    2 * (a / (2*d)) * ((p : ℝ)^2 / d) ≤ (periodTowerQuality p b : ℝ) * x := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have dpos : (0 : ℝ) < d := Nat.cast_pos.2 d0
  have dne : (d : ℝ) ≠ 0 := dpos.ne'
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast d0
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have plog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg p1
  have lg : Real.log (2*(p : ℝ)) = Real.log 2 + Real.log (p : ℝ) :=
    Real.log_mul two_ne_zero p0.ne'
  have θ := periodLog_calibration (by omega : 0 < p) hn np
  have upper : 2 * (a / (2*d)) * ((p : ℝ)^2 / d) ≤ a*(p : ℝ)^2 := by
    have e : 2*(a/(2*d))*((p : ℝ)^2/d) = a*(p : ℝ)^2 / (d : ℝ)^2 := by field_simp
    rw [e]
    exact div_le_self (by positivity) (one_le_pow₀ d1)
  refine upper.trans ((Real.log_le_log_iff (by positivity) (by unfold periodTowerQuality; positivity)).1 ?_)
  rw [Real.log_mul a0.ne' (pow_ne_zero _ p0.ne'), Real.log_pow,
    Real.log_mul (by unfold periodTowerQuality; positivity) x0.ne']
  have quality :
      Real.log (periodTowerQuality p b : ℝ) =
        224*Real.log 2 + 40*Real.log (p : ℝ) + (352*(b : ℝ)^2)*Real.log 2 := by
    unfold periodTowerQuality
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    norm_num
  rw [quality]
  change Real.log a ≤ _ + (Const.Cc : ℝ) * (2 * (d : ℝ)) ^ 2 at scale
  have bb : (d : ℝ) ≤ b := by exact_mod_cast db
  have pb : (periodTowerPrimeBound p : ℝ) ≤ b := by exact_mod_cast pbound
  have hsq : ((2*(d : ℝ))^2) ≤ (2*(b : ℝ))^2 := by gcongr
  have psq : (periodTowerPrimeBound p : ℝ)^2 ≤ (b : ℝ)^2 := by gcongr
  have cal := mul_le_mul_of_nonneg_right psq (show 0 ≤ Real.log 2 by linarith [periodLog_two_lower])
  have c0 : (0 : ℝ) ≤ Const.Cc := by positivity
  have comp : (Const.Cc : ℝ) * (2*(d : ℝ))^2 ≤ (304*(b : ℝ)^2)*Real.log 2 := by
    refine (mul_le_mul_of_nonneg_left hsq c0).trans ?_
    norm_num [Const.Cc]
    nlinarith only [mul_le_mul_of_nonneg_left periodLog_two_lower
      (show 0 ≤ 304*(b : ℝ)^2 by positivity)]
  have plus : (336*(b : ℝ)^2)*Real.log 2 ≤ (352*(b : ℝ)^2)*Real.log 2 := by
    gcongr
    linarith [periodLog_two_lower]
  norm_num only [Nat.cast_ofNat]
  linarith only [scale,θ,comp,lg,plog,periodLog_two_lower,cal,plus]

/-- The scheduler at every rank has room for the quality used by the
next tower level, including at fixed small top rank. -/
theorem periodTowerQuality_le_callTheta [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p n δ : ℕ} {η : ℚ} (hp : 0 < p) (hn : 0 < n)
    (ok : ParOk (periodCalibration p n, δ, η)) :
    periodTowerQuality p (periodTowerPrimeBound p) ≤ periodSchedulerCallTheta p n δ η := by
  let b := periodTowerPrimeBound p
  let N := periodCalibration p n
  let D := (periodSchedulerSetting ok).D
  have gap : 2 * periodTowerQuality p b ≤ N^Const.CTheta := by
    have constant : (2:ℕ)^(224+1) ≤ (2^20)^Const.CTheta := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    have conductor : p^40 ≤ p^Const.CTheta :=
      Nat.pow_le_pow_right hp (by decide)
    have degree : 1 ≤ (n^2)^Const.CTheta := Nat.pow_pos (Nat.pow_pos hn)
    have steps : (2:ℕ)^(352*b^2) ≤ (2^(4*b^2))^Const.CTheta := by
      rw [← pow_mul, show 4 * b^2 * Const.CTheta = (4*Const.CTheta)*b^2 by ring]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))
    calc
      _ = 2^(224+1) * p^40 * 1 * 2^(352*b^2) := by
        unfold periodTowerQuality
        rw [pow_succ, Nat.mul_one]
        ring
      _ ≤ (2^20)^Const.CTheta * p^Const.CTheta * (n^2)^Const.CTheta *
          (2^(4*b^2))^Const.CTheta :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul constant conductor) degree) steps
      _ = _ := by unfold N periodCalibration periodCalibrationBoost b; simp only [mul_pow]
  have delta : (N : ℝ) ≤ Delta N δ D := by
    have hD : 4 ≤ D := four_le_DOf ok
    linarith [mul_le_Delta (N := N) ok.two_le hD, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have big : (N : ℝ)^Const.CTheta ≤ periodSchedulerTheta p n δ η :=
    (pow_le_pow_left₀ (Nat.cast_nonneg N) delta _).trans (periodSchedulerSetting_theta ok).le
  have bign : N^Const.CTheta ≤ periodSchedulerTheta p n δ η := by exact_mod_cast big
  have e := periodSchedulerCallTheta_twice ok
  change periodTowerQuality p b ≤ _
  omega

end PrimeFiltration.OneField
