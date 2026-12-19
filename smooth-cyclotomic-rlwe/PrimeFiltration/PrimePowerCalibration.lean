import PrimeFiltration.PrimePowerNoLine
import PrimeFiltration.PeriodSchedulerSetting

namespace PrimeFiltration

open QL QL.Approx QL.Boot OneField

/-- The numerical degree used by the scheduler keeps the tower-prime
factor separate from the ambient conductor. -/
def primePowerCalibration (p m n : ℕ) : ℕ := 2^20 * m^3 * n^2 * 2^(4*p^2)

theorem primePowerCalibration_poly {Γ : Ctx} {p m n : Γ.ι → ℕ}
    (hp : PolyU Γ p) (hm : Poly Γ m) (hn : PolyU Γ n) :
    Poly Γ fun i => primePowerCalibration (p i) (m i) (n i) := by
  have exp := (Poly.un_const 4).un_mul (Poly.un_pow hp 2)
  exact (((Poly.const (2^20 : ℕ)).nat_mul (hm.nat_pow (Poly.un_const 3))).nat_mul
    (Poly.un_pow hn 2).toPoly).nat_mul ((Poly.const 2).nat_pow exp)

theorem primePowerCalibration_pos {p m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    0 < primePowerCalibration p m n := by unfold primePowerCalibration; positivity

/-- The setting's dyadic scale dominates the rescaled sampler width and
the no-positive-line first moment when the trace denominator is at most
the base prime. -/
theorem primePowerCalibration_covers [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p m n δ t : ℕ} {η : ℚ} (hp : 0 < p) (hn : 0 < n) (hpm : p ≤ m) (ht : t ≤ p)
    (ok : ParOk (primePowerCalibration p m n, δ, η)) :
    let N := primePowerCalibration p m n
    (32768*t*p^2*n)^2 ≤ thetaOf N δ (DOf N δ η) := by
  intro N
  have base : 32768*t*p^2*n ≤ N := by
    calc
      _ ≤ 32768*p*p^2*n := by gcongr
      _ = 32768*p^3*n := by ring
      _ ≤ 2^20*m^3*n^2 := by
        apply Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hpm _))
        exact Nat.le_self_pow two_ne_zero n
      _ ≤ N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have Np : 0 < N := primePowerCalibration_pos (hp.trans_le hpm) hn
  have main := (Nat.pow_le_pow_left base 2).trans
    (Nat.pow_le_pow_right Np (by decide : 2 ≤ Const.CTheta))
  apply main.trans
  have dle : (N : ℝ) ≤ Delta N δ (DOf N δ η) := by
    linarith [mul_le_Delta (N := N) ok.two_le (four_le_DOf ok), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have Θ := near_thetaOf ok.1 ok.2.1 (four_le_DOf ok)
  have bound := (pow_le_pow_left₀ (Nat.cast_nonneg N) dle Const.CTheta).trans Θ.le
  exact_mod_cast bound

end PrimeFiltration
