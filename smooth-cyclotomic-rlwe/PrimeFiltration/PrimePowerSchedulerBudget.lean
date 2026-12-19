import PrimeFiltration.PrimePowerTowerQuality
import PrimeFiltration.PeriodSchedulerCallTheta

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Boot QL.Approx Real RankOne OneField

set_option maxHeartbeats 2500000 in
/-- Scalar improvement conditions at any calibrating degree that bounds
the physical conductor and degree. -/
private theorem primePowerImprovementBudget_at {p n N δ D Θ g j : ℕ}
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

/-- The half-call scale meets the published dimension and probability budgets
with the trace-denominator times the base prime used as the scalar parameter. -/
theorem primePowerCallTheta_budget [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p m n t δ : ℕ} {η : ℚ} (hp : 0 < p) (hn : 0 < n)
    (hpm : p ≤ m) (ht : 0 < t) (htp : t ≤ p)
    (h : ParOk (primePowerCalibration p m n, δ, η))
    {g j : ℕ} (four : 4 ≤ 2*j) (hj : 2*j ≤ DOf (primePowerCalibration p m n) δ η) :
    PeriodSchedulerImprovementBudget (t*p) n δ g j (writtenShapeRank ((2*j) • ω δ g))
      (primePowerCallTheta p m n δ η) := by
  let N := 2^19 * m^3 * n^2 * 2^(4*p^2)
  let D := DOf (primePowerCalibration p m n) δ η
  have m0 : 0 < m := hp.trans_le hpm
  have hN : 1 ≤ N := Nat.succ_le_iff.2 (by unfold N; positivity)
  have np : t*p ≤ N := by
    calc
      _ ≤ m^2 := by rw [pow_two]; exact Nat.mul_le_mul (htp.trans hpm) hpm
      _ ≤ m^3 := Nat.pow_le_pow_right m0 (by decide)
      _ ≤ 2^19*m^3*n^2 := by
        have b : 1*m^3*1 ≤ 2^19*m^3*n^2 := Nat.mul_le_mul
          (Nat.mul_le_mul (by decide) le_rfl) (Nat.one_le_pow _ _ hn)
        simpa only [one_mul, mul_one] using b
      _ ≤ N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have nn : n ≤ N := by
    calc
      _ ≤ n^2 := Nat.le_self_pow (by decide) n
      _ ≤ 2^19*m^3*n^2 := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have twoN : 2*N = primePowerCalibration p m n := by
    unfold N primePowerCalibration
    ring
  have delta : 2*Delta N δ D = Delta (primePowerCalibration p m n) δ D := by
    unfold Delta
    rw [← twoN]
    push_cast
    ring
  let a := Delta N δ D
  have a1 : 1 ≤ a := (by norm_num : (1 : ℝ) ≤ 32).trans (le_Delta hN h.two_le (four.trans hj))
  have cal : a ^ Const.CTheta ≤ primePowerCallTheta p m n δ η := by
    have θ := (near_thetaOf h.1 h.2.1 (four_le_DOf h)).le
    change Delta (primePowerCalibration p m n) δ D ^ Const.CTheta ≤ thetaOf (primePowerCalibration p m n) δ D at θ
    rw [← delta, mul_pow] at θ
    have eq : (2 : ℝ) * (primePowerCallTheta p m n δ η : ℕ) = thetaOf (primePowerCalibration p m n) δ D := by
      exact_mod_cast primePowerCallTheta_twice h
    rw [← eq] at θ
    have scale : (2 : ℝ) ≤ 2 ^ Const.CTheta := by norm_num [Const.CTheta]
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right scale (pow_nonneg (by linarith : 0 ≤ a) _)).trans θ)
      (by norm_num)
  exact primePowerImprovementBudget_at (Nat.mul_pos ht hp) hn hN h.two_le np nn four hj cal

/-- The half-call scale covers the conductor-scaled improvement and
first-moment requirements. -/
theorem smoothCallTheta_budget [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {b m n δ : ℕ} {η : ℚ} (hm : 0 < m) (hn : 0 < n) (degree : n ≤ m)
    (h : ParOk (primePowerCalibration b m n, δ, η))
    {g j : ℕ} (four : 4 ≤ 2*j) (hj : 2*j ≤ DOf (primePowerCalibration b m n) δ η) :
    let call := primePowerCallTheta b m n δ η
    PeriodSchedulerImprovementBudget (n*m) n δ g j (writtenShapeRank ((2*j) • ω δ g)) call ∧
      (131072*n^3*m^2)^2 ≤ call := by
  intro call
  let N := 2^19 * m^3 * n^2 * 2^(4*b^2)
  let D := DOf (primePowerCalibration b m n) δ η
  have hN : 1 ≤ N := Nat.succ_le_iff.2 (by unfold N; positivity)
  have np : n*m ≤ N := by
    calc
      _ ≤ m^2 := by rw [pow_two]; exact Nat.mul_le_mul degree le_rfl
      _ ≤ m^3 := Nat.pow_le_pow_right hm (by decide)
      _ ≤ 2^19*m^3*n^2 := by
        have b : 1*m^3*1 ≤ 2^19*m^3*n^2 := Nat.mul_le_mul
          (Nat.mul_le_mul (by decide) le_rfl) (Nat.one_le_pow _ _ hn)
        simpa only [one_mul, mul_one] using b
      _ ≤ N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have nn : n ≤ N := by
    calc
      _ ≤ n^2 := Nat.le_self_pow (by decide) n
      _ ≤ 2^19*m^3*n^2 := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have twoN : 2*N = primePowerCalibration b m n := by
    unfold N primePowerCalibration
    ring
  have delta : 2*Delta N δ D = Delta (primePowerCalibration b m n) δ D := by
    unfold Delta
    rw [← twoN]
    push_cast
    ring
  let a := Delta N δ D
  have a1 : 1 ≤ a := (by norm_num : (1 : ℝ) ≤ 32).trans (le_Delta hN h.two_le (four.trans hj))
  have cal : a ^ Const.CTheta ≤ primePowerCallTheta b m n δ η := by
    have θ := (near_thetaOf h.1 h.2.1 (four_le_DOf h)).le
    change Delta (primePowerCalibration b m n) δ D ^ Const.CTheta ≤ thetaOf (primePowerCalibration b m n) δ D at θ
    rw [← delta, mul_pow] at θ
    have eq : (2 : ℝ) * (primePowerCallTheta b m n δ η : ℕ) = thetaOf (primePowerCalibration b m n) δ D := by
      exact_mod_cast primePowerCallTheta_twice h
    rw [← eq] at θ
    have scale : (2 : ℝ) ≤ 2 ^ Const.CTheta := by norm_num [Const.CTheta]
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right scale (pow_nonneg (by linarith : 0 ≤ a) _)).trans θ)
      (by norm_num)
  refine ⟨primePowerImprovementBudget_at (Nat.mul_pos hn hm) hn hN h.two_le np nn four hj cal, ?_⟩
  have wide : 131072*n^3*m^2 ≤ N^2 := by
    calc
      _ ≤ (2^19*m^3*n^2)^2 := by
        simp only [mul_pow, ← pow_mul]
        calc
          _ = 131072*m^2*n^3 := by ring
          _ ≤ _ := Nat.mul_le_mul
            (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hm (by decide : 2 ≤ 3*2)))
            (Nat.pow_le_pow_right hn (by decide : 3 ≤ 2*2))
      _ ≤ N^2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) 2
  have Na : (N : ℝ) ≤ a := by
    linarith [mul_le_Delta (N := N) h.two_le (four.trans hj), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have upper : (N : ℝ)^4 ≤ call := by
    calc
      _ ≤ a^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) Na _
      _ ≤ a^Const.CTheta := pow_le_pow_right₀ a1 (by decide)
      _ ≤ _ := cal
  have sq : (131072*n^3*m^2)^2 ≤ N^4 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul]
    exact Nat.pow_le_pow_left wide 2
  exact sq.trans (by exact_mod_cast upper)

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
theorem primePowerSquareLoss_calibration {b m p n δ : ℕ}
    (hp : 0 < p) (hn : 0 < n) (hpm : p ≤ m^3) (ν : Shape δ) :
    log (periodSquareLoss p n ν) ≤ theta0 (primePowerCalibration b m n) +
      zErr Const.Cz δ ν.cols := by
  let l := ν.cols
  let z := mRoot δ l
  let s : ℝ := 1 + l
  let N := primePowerCalibration b m n
  have sl : 1 ≤ s := le_add_of_nonneg_right (Nat.cast_nonneg l)
  have spos := zero_lt_one.trans_le sl
  have m0 : 0 < m := by
    rcases m.eq_zero_or_pos with rfl | h
    · simp at hpm
      omega
    · exact h
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (primePowerCalibration_pos (p := b) m0 hn)
  have Nlarge : 2^20*p*n^2 ≤ N := by
    refine (Nat.mul_le_mul_right (n^2) (Nat.mul_le_mul_left (2^20) hpm)).trans ?_
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have Th := le_Theta0 hN hN
  have thPos : 0 < Theta0 N N := Theta0_pos hN hN
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have mpos : 0 < z := one_le_mRoot δ l
  have hm : (z : ℝ) ≤ 4 * s^(2*δ^2) := by
    unfold z mRoot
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
  have err : periodQuadricErrorFactor p n z ≤ 16 * p * n * (21 * (n * (z : ℝ))) := by
    unfold periodQuadricErrorFactor
    gcongr
    simpa only [Nat.cast_mul] using sqrt_periodRootLog_le (n*z) (Nat.mul_pos hn mpos)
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
          mul_le_mul_of_nonneg_left (Nat.cast_le.2 Nlarge) (by norm_num))
        push_cast
        nlinarith [show 0 ≤ (p : ℝ) * n^2 by positivity]
  calc
    _ ≤ log (Theta0 N N * s^(6*δ^2)) :=
      Real.log_le_log (periodSquareLoss_pos p n ν hp hn) loss
    _ = _ := by
      rw [log_mul thPos.ne' (pow_ne_zero _ spos.ne'), log_pow]
      norm_num [theta0, zErr, Const.Cz, N, s, l]

theorem primePowerDeterminantLoss_calibration {b m p n : ℕ}
    (hp : 0 < p) (hn : 0 < n) (hpm : p ≤ m^3) :
    1 + 2 * log (320 * (p : ℝ) * n * √(periodRootLog n : ℝ)) ≤
      cphi (primePowerCalibration b m n) := by
  let N := primePowerCalibration b m n
  have m0 : 0 < m := by
    rcases m.eq_zero_or_pos with rfl | h
    · simp at hpm
      omega
    · exact h
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (primePowerCalibration_pos (p := b) m0 hn)
  have Nlarge : 2^20*p*n^2 ≤ N := by
    refine (Nat.mul_le_mul_right (n^2) (Nat.mul_le_mul_left (2^20) hpm)).trans ?_
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hlog : (0 : ℝ) < periodRootLog n := by
    exact_mod_cast Nat.succ_pos (20*n).log2
  have positive : 0 < 320 * (p : ℝ) * n * √(periodRootLog n : ℝ) := by positivity
  have le : 320 * (p : ℝ) * n * √(periodRootLog n : ℝ) ≤ Theta0 N N := by
    calc
      _ ≤ 320 * (p : ℝ) * n * (21 * n) := by gcongr; exact sqrt_periodRootLog_le n hn
      _ ≤ 13 * N := by
        refine le_trans ?_ (show (13 : ℝ) * (2^20*p*n^2 : ℕ) ≤ 13*N from
          mul_le_mul_of_nonneg_left (Nat.cast_le.2 Nlarge) (by norm_num))
        push_cast
        nlinarith [show 0 ≤ (p : ℝ) * n^2 by positivity]
      _ ≤ _ := le_Theta0 hN hN
  have log := Real.log_le_log positive le
  unfold cphi theta0
  linarith

end PrimeFiltration
