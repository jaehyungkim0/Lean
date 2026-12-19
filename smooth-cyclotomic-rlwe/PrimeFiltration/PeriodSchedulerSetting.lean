import PrimeFiltration.PeriodSchedulerCalibration

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot Real

/-- The numerical scheduler hypotheses at the calibrated conductor. -/
theorem periodSchedulerParOk {p n δ : ℕ} {η : ℚ} (hp : 0 < p) (hn : 0 < n)
    (hδ : 2 ≤ δ) (hη : 0 < η) (hη' : η ≤ 1) : ParOk (periodCalibration p n, δ, η) :=
  ⟨periodCalibration_pos hp hn, hδ, hη, hη'⟩

/-- The scheduler uses the pinned setting constructor at the calibrated
degree parameter. This leaves the physical digit and sampling ranks unchanged. -/
noncomputable def periodSchedulerSetting [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p n δ : ℕ} {η : ℚ} (h : ParOk (periodCalibration p n, δ, η)) :
    Setting Const.boot (periodCalibration p n) δ η :=
  setting h

noncomputable def periodSchedulerTheta [Part3.Apps] [Pow2Rule] (p n δ : ℕ) (η : ℚ) : ℕ :=
  thetaOf (periodCalibration p n) δ (DOf (periodCalibration p n) δ η)

theorem periodSchedulerSetting_cQ [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p n δ : ℕ} {η : ℚ} (h : ParOk (periodCalibration p n, δ, η)) :
    (periodSchedulerSetting h).cQ = 22 * log (periodSchedulerTheta p n δ η : ℚ) := rfl

theorem periodSchedulerSetting_theta [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p n δ : ℕ} {η : ℚ} (h : ParOk (periodCalibration p n, δ, η)) :
    Near (periodSchedulerTheta p n δ η) (Delta (periodCalibration p n) δ (periodSchedulerSetting h).D ^ Const.CTheta) :=
  near_thetaOf h.1 h.2.1 (four_le_DOf h)

theorem periodCalibration_poly {Γ : Ctx} {p n : Γ.ι → ℕ} (hp : PolyU Γ p) (hn : PolyU Γ n) :
    Poly Γ fun i => periodCalibration (p i) (n i) := by
  have b := periodTowerPrimeBound_poly hp
  have exp := (Poly.un_const 4).un_mul (Poly.un_pow b 2)
  exact (((Poly.const (2^20)).nat_mul hp.toPoly).nat_mul (Poly.un_pow hn 2).toPoly).nat_mul
    ((Poly.const 2).nat_pow exp)

/-- The numerical calibration is bounded by the existing scheduler room.
This permits its binary computation even for a large tower prime. -/
theorem periodCalibration_le_schedulerD [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p n δ : ℕ} {η : ℚ} (h : ParOk (periodCalibration p n, δ, η)) :
    periodCalibration p n ≤ (periodSchedulerSetting h).D := by
  let N := periodCalibration p n
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast h.one_le
  have logN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg n1
  have log2N : Real.log N ≤ Real.log (2*(N : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have logEta : 0 ≤ Real.log (1/(η : ℝ)) :=
    Real.log_nonneg (one_le_one_div h.cast_pos h.cast_le_one)
  have first : Real.log (N : ℝ) ≤ bigL N δ η := by
    unfold bigL
    linarith [sq_nonneg (δ : ℝ)]
  have second : bigL N δ η ≤ (Const.CM : ℝ) * bigL N δ η := by
    exact le_mul_of_one_le_left (logN.trans first) (by norm_num [Const.CM])
  have M : (N : ℝ) ≤ (periodSchedulerSetting h).M := by
    have e := Real.exp_le_exp.2 (first.trans second)
    rw [Real.exp_log (by positivity)] at e
    exact e.trans (near_MOf h).le
  have hD := (periodSchedulerSetting h).M_le_D
  exact (Nat.cast_le.1 M).trans (by omega)


end PrimeFiltration.OneField
