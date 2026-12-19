import SubexponentialFiltration.BinaryShapes
import PrimeFiltration.PeriodSchedulerImprovementBudget

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Module

/-- An integer calibration for the binary stage. The tensor degree only
enters logarithmically, despite the size of the frame test family. -/
def binaryCalibrationBase (p n j r : ℕ) : ℕ :=
  32 + cLow 2 + p + n + ((n*nZ 2 (2*j)).log2+1) + (r.log2+1)

def binaryCalibration (p n j r : ℕ) : ℕ := (binaryCalibrationBase p n j r)^182

private theorem log_le_log2_succ (m : ℕ) (_hm : 0 < m) : Real.log m ≤ (m.log2 : ℝ)+1 := by
  have h := (Real.log2_bounds m).2
  have pos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Real.logb, div_lt_iff₀ pos] at h
  have ll : Real.log 2 ≤ 1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) |>.trans_eq (by norm_num)
  refine h.le.trans ?_
  exact mul_le_of_le_one_right (by positivity) ll

private theorem cast_log2_le_two_log (m : ℕ) :
    (m.log2 : ℝ) ≤ 2*Real.log m := by
  cases m with
  | zero => simp
  | succ m =>
    have h := (Real.log2_bounds (m+1)).1
    have pos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    rw [Real.logb, le_div_iff₀ pos] at h
    have mul := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg (m+1).log2)
    linarith only [h, mul]

theorem binaryCalibration_numeric (p n j r : ℕ) (hp : 0 < p) (hn : 0 < n)
    (hj : 0 < j) (hr : 0 < r) :
    PeriodSchedulerImprovementBudget p n 2 1 j r (binaryCalibration p n j r) := by
  let Δ : ℝ := (binaryCalibrationBase p n j r : ℕ)
  have bounds : 32 ≤ Δ ∧ (p : ℝ) ≤ Δ ∧ (n : ℝ) ≤ Δ ∧ (cLow 2 : ℝ) ≤ Δ ∧
      ((n*nZ 2 (2*j)).log2 : ℝ)+1 ≤ Δ ∧ (r.log2 : ℝ)+1 ≤ Δ := by
    dsimp only [Δ]
    exact_mod_cast (by unfold binaryCalibrationBase; omega : 32 ≤ binaryCalibrationBase p n j r ∧
      p ≤ binaryCalibrationBase p n j r ∧ n ≤ binaryCalibrationBase p n j r ∧
      cLow 2 ≤ binaryCalibrationBase p n j r ∧
      (n*nZ 2 (2*j)).log2+1 ≤ binaryCalibrationBase p n j r ∧ r.log2+1 ≤ binaryCalibrationBase p n j r)
  have one : 1 ≤ Δ := by linarith [bounds.1]
  have hnZ : 0 < nZ 2 (2*j) := by unfold nZ; positivity
  have net : Real.log ((n : ℝ)*nZ 2 (2*j)) ≤ Δ^3 := by
    have h := (log_le_log2_succ _ (Nat.mul_pos hn hnZ)).trans bounds.2.2.2.2.1
    push_cast at h
    exact h.trans (by simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 3))
  exact periodSchedulerImprovementBudget_of hp hn hr hnZ bounds.1 bounds.2.1 bounds.2.2.1 net
    ((log_le_log2_succ r hr).trans (bounds.2.2.2.2.2.trans (by
      simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 3))))
    (bounds.2.2.2.1.trans (by simpa using pow_le_pow_right₀ one (by decide : 1 ≤ 10)))
    (by rw [binaryCalibration, Nat.cast_pow])

theorem binaryCalibrationBase_le (p n j r : ℕ) (hn : 0 < n) (hj : 0 < j) (hr : 0 < r)
    (hR : r ≤ 3*j) :
    (binaryCalibrationBase p n j r : ℝ) ≤
      160 + (cLow 2 : ℝ) + p + n + 2 * Real.log n + 66 * Real.log (2*j) := by
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have net := cast_log2_le_two_log (n*nZ 2 (2*j))
  have rk := cast_log2_le_two_log r
  have size : (nZ 2 (2*j) : ℝ) = (2*(2*(j : ℝ)))^32 := by norm_num [nZ]
  push_cast at net
  rw [size, Real.log_mul hn'.ne' (by positivity), Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at net
  have rank := Real.log_le_log hr' (show (r : ℝ) ≤ 3*(j : ℝ) by exact_mod_cast hR)
  rw [show 3*(j : ℝ) = (3/2 : ℝ)*(2*j) by ring, Real.log_mul (by norm_num) (by positivity)] at rank
  unfold binaryCalibrationBase
  push_cast
  norm_num only [Nat.cast_ofNat] at net
  linarith only [net,rk,rank,Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/2)]

theorem binaryCalibration_poly {Γ : Ctx} {p n j r : Γ.ι → ℕ}
    (hp : Poly Γ p) (hn : Poly Γ n) (hj : Poly Γ j) (hr : Poly Γ r) :
    Poly Γ fun i => binaryCalibration (p i) (n i) (j i) (r i) := by
  have net := ((QL.Poly.const (4 : ℕ)).nat_mul hj).nat_pow (Poly.un_const 32)
  have base := (((((QL.Poly.const (32+cLow 2)).nat_add hp).nat_add hn).nat_add
    ((hn.nat_mul net).nat_log2.nat_add (QL.Poly.const (1 : ℕ)))).nat_add (hr.nat_log2.nat_add (QL.Poly.const (1 : ℕ))))
  exact (base.nat_pow (Poly.un_const 182)).congr fun i => by
    simp only [binaryCalibration, binaryCalibrationBase, nZ,
      show 8*2^2 = 32 by decide, ← mul_assoc (2 : ℕ), show 2*2 = 4 by decide]

end SubexponentialFiltration
