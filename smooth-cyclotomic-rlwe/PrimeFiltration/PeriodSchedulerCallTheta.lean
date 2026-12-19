import PrimeFiltration.PeriodSchedulerBudgets

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Boot QL.Approx Real

set_option maxHeartbeats 2500000 in
/-- Scalar improvement conditions at any calibrating degree that bounds
the physical conductor and degree. -/
private theorem periodImprovementBudget_at {p n N δ D Θ g j : ℕ}
    (hp : 0 < p) (hn : 0 < n) (hN : 1 ≤ N) (hδ : 2 ≤ δ) (np : p ≤ N) (nn : n ≤ N)
    (four : 4 ≤ 2*j) (hj : 2*j ≤ D) (cal : Delta N δ D ^ Const.CTheta ≤ Θ) :
    PeriodSchedulerImprovementBudget p n δ g j (writtenShapeRank ((2*j) • ω δ g)) Θ := by
  let Δ := Delta N δ D
  let r := writtenShapeRank ((2*j) • ω δ g)
  let z := nZ δ (2*j)
  have hD : 4 ≤ D := four.trans hj
  have hΔ : 32 ≤ Δ := le_Delta hN hδ hD
  have dpos : 0 < Δ := by linarith
  have d1 : 1 ≤ Δ := by linarith
  have Nle : (N : ℝ) ≤ Δ := by linarith [mul_le_Delta (N := N) hδ hD, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have pd := (show (p : ℝ) ≤ N by exact_mod_cast np).trans Nle
  have nd := (show (n : ℝ) ≤ N by exact_mod_cast nn).trans Nle
  have dim := writtenShapeRank_eq_dimV ((2*j) • ω δ g)
  have hr : 0 < r := by unfold r; rw [dim]; exact dimV_pos _
  have hz : 0 < z := by
    unfold z nZ
    have d : 0 < δ := by omega
    have m : 0 < 2*j := by omega
    positivity
  have powΔ : (2 : ℝ)^δ^2 ≤ Δ := by
    have n1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    calc
      _ ≤ (2 : ℝ)^δ^2 * N * 2 := by
        exact ((le_mul_of_one_le_right (by positivity) n1).trans
          (le_mul_of_one_le_right (by positivity) (by norm_num)))
      _ ≤ _ := two_mul_le_Delta hD
  have sqΔ : (δ : ℝ)^2 ≤ Δ := (by exact_mod_cast (Nat.lt_two_pow_self (n := δ^2)).le :
    (δ : ℝ)^2 ≤ (2 : ℝ)^δ^2).trans powΔ
  have δΔ : (δ : ℝ) ≤ Δ := by
    have h' : (2 : ℝ) ≤ δ := by exact_mod_cast hδ
    nlinarith [sqΔ, mul_nonneg (show 0 ≤ (δ : ℝ) by positivity) (show 0 ≤ (δ : ℝ) - 1 by linarith)]
  have logD : log (D : ℝ) ≤ Δ := by
    have lg := two_le_lg hD
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hd : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
    calc
      _ ≤ logb 2 (D : ℝ) := log_le_logb hd
      _ ≤ _ := by
        unfold Δ Delta
        exact le_mul_of_one_le_left (by linarith)
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hN)
  have logδm : log ((δ : ℝ)*(2*j : ℕ)) ≤ 2*Δ := by
    have mpos : 0 < (2*j : ℕ) := by omega
    calc
      _ = log δ + log (2*j : ℕ) := log_mul (by exact_mod_cast (by omega : δ ≠ 0)) (by exact_mod_cast mpos.ne')
      _ ≤ Δ+Δ := add_le_add ((log_le_self (Nat.cast_nonneg _)).trans δΔ)
        ((log_le_log (Nat.cast_pos.2 mpos) (Nat.cast_le.2 hj)).trans logD)
      _ = _ := by ring
  have cube : 32*Δ^2 ≤ Δ^3 := by
    rw [pow_succ' Δ 2]
    gcongr
  have net : log ((n : ℝ)*z) ≤ Δ^3 := by
    have b := mul_le_mul sqΔ logδm (by
      apply log_nonneg
      have hmul : 1 ≤ δ*(2*j) := by nlinarith
      exact_mod_cast hmul) dpos.le
    unfold z
    rw [log_mul (Nat.cast_ne_zero.2 hn.ne') (Nat.cast_ne_zero.2 hz.ne'), log_nZ]
    push_cast at b ⊢
    have nlog := (log_le_self (Nat.cast_nonneg n : (0 : ℝ) ≤ n)).trans nd
    nlinarith only [b, cube, nlog, show Δ ≤ Δ^2 by simpa using pow_le_pow_right₀ d1 (show 1 ≤ 2 by decide)]
  have rank : log (r : ℝ) ≤ Δ^3 := by
    let cols := ((2*j) • ω δ g).cols
    have hcols : cols ≤ D := by
      change ((2*j) • ω δ g).cols ≤ D
      rw [cols_smul]
      exact (Nat.mul_le_mul_left _ (cols_ω_le g)).trans (by simpa using hj)
    have exponent : δ * (δ - 1) / 2 ≤ δ^2 :=
      (Nat.div_le_self ..).trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
    have b : r ≤ (1+D)^δ^2 := by
      unfold r
      rw [dim]
      exact (dimV_le _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by positivity) exponent))
    have posD : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    have logPlus : log (1+D : ℝ) ≤ 2*Δ := by
      have dD : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
      calc
        _ ≤ log (2*(D : ℝ)) := log_le_log (by positivity) (by linarith)
        _ = log 2 + log (D : ℝ) := log_mul two_ne_zero posD.ne'
        _ ≤ _ := by linarith [log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
    have br := log_le_log (Nat.cast_pos.2 hr) (Nat.cast_le.2 b)
    push_cast at br
    rw [log_pow] at br
    push_cast at br
    have lp : 1 ≤ (1 : ℝ) + D := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have prod := mul_le_mul sqΔ logPlus (log_nonneg lp) dpos.le
    nlinarith only [br, prod, cube, sq_nonneg Δ]
  have cut : (cLow δ : ℝ) ≤ Δ^10 := by
    rw [cLow, mul_comm, pow_mul]
    push_cast
    gcongr
  exact periodSchedulerImprovementBudget_of hp hn hr hz hΔ pd nd net rank cut
    (by simpa only [Const.CTheta] using cal)

/-- One binary digit of slack is reserved for the final dyadic reset. -/
noncomputable def periodSchedulerCallTheta [Part3.Apps] [Pow2Rule] (p n δ : ℕ) (η : ℚ) : ℕ :=
  periodSchedulerTheta p n δ η / 2

theorem periodSchedulerCallTheta_poly [Part3.Apps] [Pow2Rule] {Γ : Ctx} {u : Γ.ι → ℕ}
    (hu : Poly Γ u) : Poly Γ fun i => u i / 2 := hu.nat_div (Poly.const 2)

theorem periodSchedulerCallTheta_twice [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p n δ : ℕ} {η : ℚ} (h : ParOk (periodCalibration p n, δ, η)) :
    2 * periodSchedulerCallTheta p n δ η = periodSchedulerTheta p n δ η := by
  have low : 2 ≤ periodSchedulerTheta p n δ η := by
    have delta := le_Delta h.1 h.2.1 (four_le_DOf h)
    have lo : (2 : ℝ) ≤ Delta (periodCalibration p n) δ (periodSchedulerSetting h).D ^ Const.CTheta := by
      calc
        _ ≤ (32 : ℝ) ^ Const.CTheta := by norm_num [Const.CTheta]
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) delta _
    exact_mod_cast lo.trans (periodSchedulerSetting_theta h).le
  obtain ⟨a,e⟩ := (periodSchedulerSetting_theta h).pow.even low
  change 2 * (periodSchedulerTheta p n δ η / 2) = periodSchedulerTheta p n δ η
  omega

theorem periodSchedulerCallTheta_ge_one [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p n δ : ℕ} {η : ℚ} (h : ParOk (periodCalibration p n, δ, η)) :
    1 ≤ periodSchedulerCallTheta p n δ η := by
  have e := periodSchedulerCallTheta_twice h
  have hpos : 0 < (periodSchedulerTheta p n δ η : ℝ) := (periodSchedulerSetting_theta h).pos
  have np : 0 < periodSchedulerTheta p n δ η := by exact_mod_cast hpos
  omega

theorem periodSchedulerCallTheta_pow [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p n δ : ℕ} {η : ℚ} (h : ParOk (periodCalibration p n, δ, η)) :
    IsPow2 (periodSchedulerCallTheta p n δ η : ℚ) := by
  let Θ := periodSchedulerTheta p n δ η
  let w := periodSchedulerCallTheta p n δ η
  obtain ⟨k,hk⟩ := (periodSchedulerSetting_theta h).pow
  have e : (2 : ℝ)*w = Θ := by exact_mod_cast periodSchedulerCallTheta_twice h
  have y : ((w : ℚ) : ℝ) = 2 ^ (k-1) := by
    rw [zpow_sub₀ two_ne_zero, zpow_one, ← hk, ← e]
    push_cast
    ring
  exact ⟨k-1, y⟩

theorem periodSchedulerCallTheta_budget [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p n δ : ℕ} {η : ℚ} (h : ParOk (periodCalibration p n, δ, η))
    (hp : 0 < p) (hn : 0 < n) {g j : ℕ} (four : 4 ≤ 2*j)
    (hj : 2*j ≤ (periodSchedulerSetting h).D) :
    PeriodSchedulerImprovementBudget p n δ g j (writtenShapeRank ((2*j) • ω δ g))
      (periodSchedulerCallTheta p n δ η) := by
  let N := 2^19*p*n^2*periodCalibrationBoost p
  let D := (periodSchedulerSetting h).D
  have hN : 1 ≤ N := by
    exact Nat.mul_pos (by positivity) (periodCalibrationBoost_pos p)
  have np : p ≤ N := by
    calc p = 1*p*1 := by ring
      _ ≤ 2^19*p*n^2 := Nat.mul_le_mul (Nat.mul_le_mul (by decide) le_rfl) (Nat.one_le_pow _ _ hn)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (periodCalibrationBoost_pos p)
  have nn : n ≤ N := by
    calc n = 1*1*(n*1) := by ring
      _ ≤ 2^19*p*n^2 := Nat.mul_le_mul (Nat.mul_le_mul (by decide) hp)
        (by rw [pow_two]; exact Nat.mul_le_mul_left n hn)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (periodCalibrationBoost_pos p)
  have twoN : 2*N = periodCalibration p n := by
    unfold N periodCalibration
    ring
  have delta : 2*Delta N δ D = Delta (periodCalibration p n) δ D := by
    unfold Delta
    rw [← twoN]
    push_cast
    ring
  let a := Delta N δ D
  have a1 : 1 ≤ a := (by norm_num : (1 : ℝ) ≤ 32).trans (le_Delta hN h.2.1 (four.trans hj))
  have cal : a ^ Const.CTheta ≤ periodSchedulerCallTheta p n δ η := by
    have θ := (periodSchedulerSetting_theta h).le
    rw [← delta, mul_pow] at θ
    have eq : (2 : ℝ) * (periodSchedulerCallTheta p n δ η : ℕ) = periodSchedulerTheta p n δ η := by
      exact_mod_cast periodSchedulerCallTheta_twice h
    rw [← eq] at θ
    have scale : (2 : ℝ) ≤ 2 ^ Const.CTheta := by norm_num [Const.CTheta]
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right scale (pow_nonneg (by linarith : 0 ≤ a) _)).trans θ)
      (by norm_num)
  exact periodImprovementBudget_at hp hn hN h.2.1 np nn four hj cal

end PrimeFiltration.OneField
