import PrimeFiltration.PrimePowerCalibration

namespace PrimeFiltration

open QL QL.Boot QL.Approx OneField

/-- The largest tower step controls the exponential factor of the numerical
calibration. The conductor supplies the polynomial arithmetic scale. -/
def smoothCalibration (b m n : ℕ) : ℕ := primePowerCalibration b m n

theorem smoothCalibration_poly {Γ : Ctx} {b m n : Γ.ι → ℕ}
    (hb : PolyU Γ b) (hm : Poly Γ m) (hn : PolyU Γ n) :
    Poly Γ fun i => smoothCalibration (b i) (m i) (n i) :=
  primePowerCalibration_poly hb hm hn

/-- The scheduler scale covers the conductor and degree factors in the
real-field sampler and first-moment parameter bounds. -/
theorem smoothCalibration_covers [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {b m n δ : ℕ} {η : ℚ} (hm : 0 < m) (hn : 0 < n)
    (ok : ParOk (smoothCalibration b m n, δ, η)) :
    let N := smoothCalibration b m n
    (131072*n^3*m^2)^2 ≤ thetaOf N δ (DOf N δ η) := by
  intro N
  have cN : 2^20 * m^3 * n^2 ≤ N := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have base : 131072*n^3*m^2 ≤ N^2 := by
    calc
      _ ≤ (2^20*m^3*n^2)^2 := by
        simp only [mul_pow, ← pow_mul]
        calc
          _ = 131072 * m^2 * n^3 := by ring
          _ ≤ _ := by
            exact Nat.mul_le_mul
              (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hm (by decide : 2 ≤ 3*2)))
              (Nat.pow_le_pow_right hn (by decide : 3 ≤ 2*2))
      _ ≤ N^2 := Nat.pow_le_pow_left cN 2
  have Np : 0 < N := primePowerCalibration_pos hm hn
  have main : (131072*n^3*m^2)^2 ≤ N^Const.CTheta := by
    calc
      _ ≤ (N^2)^2 := Nat.pow_le_pow_left base 2
      _ = N^4 := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right Np (by decide)
  apply main.trans
  have dle : (N : ℝ) ≤ Delta N δ (DOf N δ η) := by
    linarith [mul_le_Delta (N := N) ok.two_le (four_le_DOf ok), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have Θ := near_thetaOf ok.1 ok.2.1 (four_le_DOf ok)
  have bound := (pow_le_pow_left₀ (Nat.cast_nonneg N) dle Const.CTheta).trans Θ.le
  exact_mod_cast bound

end PrimeFiltration
