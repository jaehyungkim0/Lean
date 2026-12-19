import SubexponentialFiltration.Recursion
import PrimeFiltration.PrimePowerTowerQuality

namespace SubexponentialFiltration

open PrimeFiltration QL QL.P01 QL.Boot QL.Approx OneField

/-- A numerical scheduler parameter that allows any fixed power of the
conductor as the required plane quality. This parameter does not represent
any factorization or smoothness assumption on the input. -/
def schedulerCap (e m : ℕ) : ℕ :=
  Nat.sqrt ((e + 1) * Nat.clog 2 (2 * m)) + 1

theorem schedulerCap_square_bounds (e m : ℕ) :
    (e + 1) * Nat.clog 2 (2 * m) ≤ (schedulerCap e m)^2 ∧
      (schedulerCap e m)^2 ≤ 4 * ((e + 1) * Nat.clog 2 (2 * m) + 1) := by
  let a := (e + 1) * Nat.clog 2 (2 * m)
  have hl := Nat.lt_succ_sqrt' a
  have hu := Nat.sqrt_le' a
  change a ≤ (a.sqrt + 1)^2 ∧ (a.sqrt + 1)^2 ≤ 4 * (a+1)
  exact ⟨hl.le, by nlinarith [sq_nonneg ((a.sqrt : ℤ) - 1)]⟩

theorem schedulerCallQuality_ge (e m : ℕ) (hm : 0 < m) :
    m^e ≤ primePowerTowerQuality m (schedulerCap e m) := by
  let l := Nat.clog 2 (2*m)
  have hl : m ≤ 2^l := (by omega : m ≤ 2*m).trans (Nat.le_pow_clog (by decide) _)
  have hle : l*e ≤ (schedulerCap e m)^2 := by
    have h := (schedulerCap_square_bounds e m).1
    nlinarith only [h, Nat.zero_le l]
  calc
    _ ≤ (2^l)^e := Nat.pow_le_pow_left hl _
    _ = 2^(l*e) := (pow_mul ..).symm
    _ ≤ 2^(352*(schedulerCap e m)^2) := by
      apply Nat.pow_le_pow_right (by decide)
      exact hle.trans (Nat.le_mul_of_pos_left _ (by decide))
    _ ≤ _ := by
      unfold primePowerTowerQuality
      apply Nat.le_mul_of_pos_left
      positivity

theorem schedulerCap_poly {Γ : Ctx} {m : Γ.ι → ℕ} (e : ℕ) (hm : Poly Γ m) :
    PolyU Γ fun i => schedulerCap e (m i) :=
  (((Poly.un_const (e + 1)).un_mul ((Poly.const 2).un_clog ((Poly.const 2).nat_mul hm))).un_sqrt).un_add
    (Poly.un_const 1)

/-- The numerical calibration stays polynomial in the conductor and the
real field degree, for every fixed plane-quality exponent. -/
theorem schedulerCalibration_le (e m n : ℕ) (hm : 1 ≤ m) :
    primePowerCalibration (schedulerCap e m) m n ≤
      2^36 * m^3 * n^2 * (4*m)^(16*(e+1)) := by
  let l := Nat.clog 2 (2*m)
  have hl : 1 ≤ l := by
    by_contra! h
    have he : l = 0 := by omega
    have b := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2*m)
    change 2*m ≤ 2^l at b
    rw [he, pow_zero] at b
    omega
  have hpow : (2 : ℕ)^l ≤ 4*m := by
    have h := Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) (by omega : 1 < 2*m)
    change (2 : ℕ)^(l-1) < 2*m at h
    rw [← Nat.sub_add_cancel hl, pow_succ]
    omega
  have hcap := (schedulerCap_square_bounds e m).2
  have hexp : 4 * (schedulerCap e m)^2 ≤ 16 + l*(16*(e+1)) := by nlinarith only [hcap]
  unfold primePowerCalibration
  calc
    _ ≤ 2^20*m^3*n^2 * 2^(16+l*(16*(e+1))) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
    _ = 2^36*m^3*n^2 * (2^l)^(16*(e+1)) := by rw [pow_add, pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow _)

end SubexponentialFiltration
