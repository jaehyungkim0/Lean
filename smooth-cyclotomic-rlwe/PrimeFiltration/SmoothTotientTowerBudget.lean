import PrimeFiltration.PrimePowerTowerRoom
import PrimeFiltration.SmoothTotientCalibration

namespace PrimeFiltration

open QL QL.Approx QL.Boot Real

/-- The real recursion's room bound at rank at most twice the largest
tower prime, expressed in the smoothness parameter of the theorem. -/
theorem smoothTowerRoom_le [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {b m n δ : ℕ} {η : ℚ} (hm : 2 ≤ m) (hb : 1 ≤ b) (hn : n ≤ m) (rank : δ ≤ 2*b)
    (ok : ParOk (smoothCalibration b m n, δ, η))
    (accuracy : (1 : ℝ) / (η : ℝ) ≤ 4 * m) :
    let C : ℝ := 4 + 132*(Const.CM + 4) + 16*Const.CD
    (room δ (2 * (setting ok).D) : ℝ) ≤
      exp (C * ((b : ℝ)^2 * log (2*(m : ℝ)) + (b : ℝ)^4)) := by
  intro C
  let B : ℕ := (Const.CM + 4) * (2*b)^2
  let A : ℕ := (2*b)^2 + (23+4*b^2)*B + Const.CD*(2*b)^4
  have roomBound : room δ (2 * (setting ok).D) ≤ 2^A*m^(6*B) :=
    primePowerTowerRoom_le hn rank ok accuracy
  refine (Nat.cast_le.mpr roomBound).trans ?_
  have mp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have bp : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have bs : (b : ℝ)^2 ≤ (b : ℝ)^4 := pow_le_pow_right₀ bp (by decide)
  have mulB : (B : ℝ) = 4*(Const.CM + 4)*(b : ℝ)^2 := by
    dsimp [B]
    push_cast
    ring
  have upperA : (A : ℝ) ≤ (4+108*(Const.CM+4)+16*Const.CD)*(b : ℝ)^4 := by
    dsimp [A]
    push_cast
    rw [mulB]
    have coeff : (0 : ℝ) ≤ 4 + 92*(Const.CM+4) := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left bs coeff]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have eq : (2 : ℝ)^A * (m : ℝ)^(6*B) =
      exp ((A : ℝ) * log 2 + (6*B : ℕ) * log (m : ℝ)) := by
    rw [exp_add, exp_nat_mul, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2), exp_log mp]
  rw [eq]
  apply exp_le_exp.mpr
  have logTwo : log 2 ≤ 1 := by interval
  have logM : log (m : ℝ) ≤ log (2*(m : ℝ)) := Real.log_le_log mp (by linarith)
  have left : (A : ℝ) * log 2 ≤ (4+108*(Const.CM+4)+16*Const.CD)*(b : ℝ)^4 :=
    (mul_le_of_le_one_right (Nat.cast_nonneg A) logTwo).trans upperA
  have right : (6*B : ℕ) * log (m : ℝ) ≤ 24*(Const.CM+4)*(b : ℝ)^2 * log (2*(m : ℝ)) := by
    push_cast
    rw [mulB]
    calc
      _ ≤ (6 : ℝ) * (4*(Const.CM+4)*(b : ℝ)^2) * log (2*(m : ℝ)) := by gcongr
      _ = _ := by ring
  have nonneg : 0 ≤ (b : ℝ)^2 * log (2*(m : ℝ)) := by
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_cast; omega))
  have cA : 4+108*(Const.CM+4)+16*Const.CD ≤ C := by
    dsimp [C]
    linarith [Nat.cast_nonneg (α := ℝ) Const.CM, Nat.cast_nonneg (α := ℝ) Const.CD]
  have cB : 24*(Const.CM+4) ≤ C := by
    dsimp [C]
    linarith [Nat.cast_nonneg (α := ℝ) Const.CM, Nat.cast_nonneg (α := ℝ) Const.CD]
  have hA := mul_le_mul_of_nonneg_right cA (show 0 ≤ (b : ℝ)^4 by positivity)
  have hB := mul_le_mul_of_nonneg_right cB nonneg
  push_cast at left right ⊢
  nlinarith only [left, right, hA, hB]

end PrimeFiltration
