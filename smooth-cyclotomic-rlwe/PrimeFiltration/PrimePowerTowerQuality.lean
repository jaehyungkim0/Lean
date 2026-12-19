import PrimeFiltration.PrimePowerCalibration
import PrimeFiltration.PrimePowerTowerForward

namespace PrimeFiltration

open QL QL.Approx QL.Boot OneField

/-- Half the setting's dyadic scale is available for the next plane call. -/
noncomputable def primePowerCallTheta [Part3.Apps] [Pow2Rule] (p m n δ : ℕ) (η : ℚ) : ℕ :=
  let N := primePowerCalibration p m n
  thetaOf N δ (DOf N δ η) / 2

theorem primePowerCallTheta_twice [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p m n δ : ℕ} {η : ℚ} (ok : ParOk (primePowerCalibration p m n, δ, η)) :
    let N := primePowerCalibration p m n
    2 * primePowerCallTheta p m n δ η = thetaOf N δ (DOf N δ η) := by
  intro N
  let Θ := thetaOf N δ (DOf N δ η)
  have delta := le_Delta ok.1 ok.2.1 (four_le_DOf ok)
  have near := near_thetaOf ok.1 ok.2.1 (four_le_DOf ok)
  have low : 2 ≤ Θ := by
    have lo : (2 : ℝ) ≤ Delta N δ (DOf N δ η) ^ Const.CTheta := by
      calc
        _ ≤ (32 : ℝ) ^ Const.CTheta := by norm_num [Const.CTheta]
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) delta _
    exact_mod_cast lo.trans near.le
  have even : Even Θ := near.pow.even low
  change 2 * (Θ / 2) = Θ
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp even)

theorem primePowerCallTheta_pow [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p m n δ : ℕ} {η : ℚ} (ok : ParOk (primePowerCalibration p m n, δ, η)) :
    IsPow2 (primePowerCallTheta p m n δ η : ℚ) := by
  let w := primePowerCallTheta p m n δ η
  let N := primePowerCalibration p m n
  let Θ := thetaOf N δ (DOf N δ η)
  obtain ⟨k, hk⟩ := (near_thetaOf ok.1 ok.2.1 (four_le_DOf ok)).pow
  have e : (2 : ℝ)*w = Θ := by exact_mod_cast primePowerCallTheta_twice ok
  have y : ((w : ℚ) : ℝ) = 2 ^ (k-1) := by
    rw [zpow_sub₀ two_ne_zero, zpow_one, ← hk, ← e]
    push_cast
    ring
  exact ⟨k-1, y⟩

/-- The reserved call scale covers the quality for every child degree
using the ambient conductor and the base prime as the step cap. -/
theorem primePowerTowerQuality_le_callTheta [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p m n δ : ℕ} {η : ℚ} (hm : 0 < m) (hn : 0 < n)
    (ok : ParOk (primePowerCalibration p m n, δ, η)) :
    primePowerTowerQuality m p ≤ primePowerCallTheta p m n δ η := by
  let N := primePowerCalibration p m n
  let D := DOf N δ η
  have gap : 2 * primePowerTowerQuality m p ≤ N^Const.CTheta := by
    have constant : (2:ℕ)^(224+1) ≤ (2^20)^Const.CTheta := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    have conductor : m^64 ≤ (m^3)^Const.CTheta := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hm (by decide)
    have degree : 1 ≤ (n^2)^Const.CTheta := Nat.succ_le_of_lt (by positivity)
    have steps : (2:ℕ)^(352*p^2) ≤ (2^(4*p^2))^Const.CTheta := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ (4 * Const.CTheta) * p^2 :=
          Nat.mul_le_mul_right _ (by decide : 352 ≤ 4 * Const.CTheta)
        _ = _ := by ac_rfl
    calc
      _ = 2^(224+1) * m^64 * 1 * 2^(352*p^2) := by
        unfold primePowerTowerQuality
        rw [pow_succ, Nat.mul_one]
        ring
      _ ≤ (2^20)^Const.CTheta * (m^3)^Const.CTheta * (n^2)^Const.CTheta *
          (2^(4*p^2))^Const.CTheta :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul constant conductor) degree) steps
      _ = _ := by unfold N primePowerCalibration; simp only [mul_pow]
  have delta : (N : ℝ) ≤ Delta N δ D := by
    linarith [mul_le_Delta (N := N) ok.two_le (four_le_DOf ok), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have big : (N : ℝ)^Const.CTheta ≤ thetaOf N δ D :=
    (pow_le_pow_left₀ (Nat.cast_nonneg N) delta _).trans
      (near_thetaOf ok.1 ok.2.1 (four_le_DOf ok)).le
  have bign : N^Const.CTheta ≤ thetaOf N δ D := by exact_mod_cast big
  have e := primePowerCallTheta_twice ok
  change 2 * primePowerCallTheta p m n δ η = thetaOf N δ D at e
  omega

private theorem primePower_logCalibration {p m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (nm : n ≤ m) :
    theta0 (primePowerCalibration p m n) ≤
      3 + 42 * Real.log 2 + 10 * Real.log (m : ℝ) +
        8 * (p : ℝ)^2 * Real.log 2 := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have n0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have lg : Real.log (2 * (primePowerCalibration p m n : ℝ)) =
      21 * Real.log 2 + 3 * Real.log (m : ℝ) + 2 * Real.log (n : ℝ) +
        4 * (p : ℝ)^2 * Real.log 2 := by
    unfold primePowerCalibration
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_mul two_ne_zero (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (pow_ne_zero _ n0.ne'),
      Real.log_mul (by positivity) (pow_ne_zero _ m0.ne')]
    simp only [Real.log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have bound := theta0_le (primePowerCalibration_pos (p := p) hm hn)
  rw [lg] at bound
  have cmp := Real.log_le_log n0 (Nat.cast_le.2 nm)
  linarith

/-- The lifted form's scale is covered by one quality across the tower,
with a trace-dual clearing factor at most the square of the conductor. -/
theorem primePowerTowerQuality_covers {p m n d c : ℕ} (hm : 0 < m) (hn : 0 < n)
    (nm : n ≤ m) (d0 : 0 < d) (dp : d ≤ p) (c0 : 0 < c) (cm : c ≤ m^2)
    {x a : ℝ} (x0 : 0 < x) (a0 : 0 < a)
    (scale : Real.log a ≤ 2*(Real.log x/2 + 4*Real.log (2*(m : ℝ))) +
      1 + 4*theta0 (primePowerCalibration p m n) + Const.boot.Cc * (2*(d : ℝ))^2) :
    2 * (a / (2*d)) * ((c : ℝ)^2 / d) ≤ (primePowerTowerQuality m p : ℝ) * x := by
  have m0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have cR : (0 : ℝ) < c := Nat.cast_pos.mpr c0
  have dR : (0 : ℝ) < d := Nat.cast_pos.mpr d0
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast d0
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have logm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg m1
  have lg : Real.log (2*(m : ℝ)) = Real.log 2 + Real.log (m : ℝ) :=
    Real.log_mul two_ne_zero m0.ne'
  have lg2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have θ := primePower_logCalibration (p := p) hm hn nm
  have upper : 2 * (a / (2*d)) * ((c : ℝ)^2 / d) ≤ a*(c : ℝ)^2 := by
    have e : 2*(a/(2*d))*((c : ℝ)^2/d) = a*(c : ℝ)^2 / (d : ℝ)^2 := by field_simp
    rw [e]
    exact div_le_self (by positivity) (one_le_pow₀ d1)
  refine upper.trans ((Real.log_le_log_iff (by positivity)
    (by unfold primePowerTowerQuality; positivity)).1 ?_)
  rw [Real.log_mul a0.ne' (pow_ne_zero _ cR.ne'), Real.log_pow,
    Real.log_mul (by unfold primePowerTowerQuality; positivity) x0.ne']
  have quality : Real.log (primePowerTowerQuality m p : ℝ) =
      224*Real.log 2 + 64*Real.log (m : ℝ) + (352*(p : ℝ)^2)*Real.log 2 := by
    unfold primePowerTowerQuality
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    norm_num
  rw [quality]
  have clog := Real.log_le_log cR (show (c : ℝ) ≤ (m : ℝ)^2 by exact_mod_cast cm)
  rw [Real.log_pow] at clog
  change Real.log a ≤ _ + (Const.Cc : ℝ) * (2 * (d : ℝ)) ^ 2 at scale
  have dpR : (d : ℝ) ≤ p := by exact_mod_cast dp
  have hsq : ((2*(d : ℝ))^2) ≤ (2*(p : ℝ))^2 := by gcongr
  have comp : (Const.Cc : ℝ) * (2*(d : ℝ))^2 ≤ (304*(p : ℝ)^2)*Real.log 2 := by
    refine (mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ Const.Cc)).trans ?_
    norm_num [Const.Cc]
    nlinarith only [mul_le_mul_of_nonneg_right lg2
      (show 0 ≤ 304*(p : ℝ)^2 by positivity)]
  have plus : (336*(p : ℝ)^2)*Real.log 2 ≤ (352*(p : ℝ)^2)*Real.log 2 := by
    gcongr
    linarith
  rw [lg] at scale
  have first : Real.log a ≤ Real.log x + 176 * Real.log 2 + 48 * Real.log (m : ℝ) +
      13 + (336 * (p : ℝ)^2)*Real.log 2 := by
    linear_combination scale + 4 * θ + comp
  norm_num at clog
  calc
    _ ≤ (Real.log x + 176 * Real.log 2 + 48 * Real.log (m : ℝ) +
        13 + (336 * (p : ℝ)^2)*Real.log 2) + 2 * (2 * Real.log (m : ℝ)) :=
      add_le_add first (mul_le_mul_of_nonneg_left clog (by norm_num))
    _ ≤ _ := by linarith only [lg2, logm, plus]

end PrimeFiltration
