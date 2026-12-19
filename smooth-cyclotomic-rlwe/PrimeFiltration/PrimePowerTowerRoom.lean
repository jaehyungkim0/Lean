import PrimeFiltration.PrimePowerTowerQuality
import PrimeFiltration.PeriodTowerRoom

namespace PrimeFiltration

open QL QL.Approx QL.Boot

/-- For fixed base prime and rank cap, one calibrated scheduler has
polynomial enumeration room in the ambient conductor. -/
theorem primePowerTowerRoom_le [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p m n δ R : ℕ} {η : ℚ} (hn : n ≤ m) (rank : δ ≤ R)
    (ok : ParOk (primePowerCalibration p m n, δ, η))
    (accuracy : (1 : ℝ) / (η : ℝ) ≤ 4 * m) :
    let B := (Const.CM + 4) * R^2
    let A := R^2 + (23 + 4*p^2)*B + Const.CD*R^4
    room δ (2 * (setting ok).D) ≤ 2^A * m^(6*B) := by
  intro B A
  let N := primePowerCalibration p m n
  let P := setting ok
  let E := (Const.CM + 4) * δ^2
  let G := Const.CD * δ^4
  have roomBound : room δ (2 * P.D) ≤ 2^(δ^2) * mDim N δ η := by
    have h : 2 * P.D + 2 ≤ 2 * (2 * P.D + 1) := by omega
    unfold room
    exact (Nat.pow_le_pow_left h _).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _
        ((Nat.le_mul_of_pos_left _ (show 0 < N from ok.one_le)).trans P.mul_pow_le_mDim))
  have mpos : 0 < m := by
    by_contra! e
    have z : m = 0 := by omega
    rw [z, Nat.cast_zero, mul_zero] at accuracy
    exact (not_le_of_gt (one_div_pos.mpr ok.cast_pos)) accuracy
  have base : (2 * (N : ℝ) / (η : ℝ)) ≤ ((2^(23 + 4*p^2) * m^6 : ℕ) : ℝ) := by
    have boundN : N ≤ 2^(20 + 4*p^2) * m^5 := by
      calc
        _ ≤ 2^20 * m^3 * m^2 * 2^(4*p^2) := by
          unfold N primePowerCalibration
          gcongr
        _ = _ := by rw [pow_add]; ring
    rw [div_eq_mul_inv, ← one_div]
    have H := mul_le_mul (show 2 * (N : ℝ) ≤ 2 * ((2^(20 + 4*p^2)*m^5 : ℕ) : ℝ) by
      exact_mod_cast Nat.mul_le_mul_left 2 boundN) accuracy (one_div_pos.mpr ok.cast_pos).le (by positivity)
    apply H.trans_eq
    push_cast
    rw [show 23 + 4*p^2 = 3 + (20 + 4*p^2) by omega, pow_add]
    ring
  have baseOne : 1 ≤ (2^(23 + 4*p^2) * m^6 : ℕ) :=
    Nat.succ_le_of_lt (by positivity)
  have Ebound : E ≤ B := by dsimp [E, B]; gcongr
  have Gbound : G ≤ Const.CD * R^4 := by dsimp [G]; gcongr
  have dimBound : mDim N δ η ≤ (2^(23 + 4*p^2) * m^6)^B * 2^(Const.CD * R^4) := by
    apply Nat.ceil_le.mpr
    change (2 * (N : ℝ) / (η : ℝ))^E * (2 : ℝ)^G ≤ _
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have b0 : 0 ≤ 2 * (N : ℝ) / (η : ℝ) :=
      div_nonneg (by positivity) ok.cast_pos.le
    have term := (pow_le_pow_left₀ b0 base E).trans
      (pow_le_pow_right₀ (by exact_mod_cast baseOne) Ebound)
    exact mul_le_mul term (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) Gbound)
      (by positivity) (by positivity)
  have rankSq : δ^2 ≤ R^2 := by gcongr
  calc
    _ ≤ _ := roomBound
    _ ≤ 2^(R^2) * ((2^(23 + 4*p^2) * m^6)^B * 2^(Const.CD*R^4)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) rankSq) dimBound
    _ = _ := by unfold A; rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]; ac_rfl

end PrimeFiltration
