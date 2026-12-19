import PrimeFiltration.SmoothTotientTowerBudget
import PrimeFiltration.PeriodTowerDyadicCap

namespace PrimeFiltration

open Real OneField

/-- A common polynomial of the local room fits a dyadic cap whose
logarithm is linear in the stated smooth-totient size. -/
theorem smoothTowerDyadicCap (a c : ℕ) :
    ∃ A : ℕ, ∀ {m b : ℕ}, 2 ≤ m → 2 ≤ b →
      ∃ s : ℕ, Nat.log 2 m ≤ s ∧ (s : ℝ) ≤ A * periodSmoothSize m b ∧
        ∀ M : ℕ, (M : ℝ) ≤ exp (c * periodSmoothSize m b) → (M+2)^a ≤ 2^s := by
  refine ⟨2*(a*(c+2)+1)+1, ?_⟩
  intro m b hm hb
  let S := periodSmoothSize m b
  let X := (2 : ℝ)*(a*(c+2)+1)*S
  let s := ⌈X⌉₊
  have mpos : 0 < m := by omega
  have S1 : 1 ≤ S := periodSmoothSize_one_le mpos hb
  have S0 : 0 ≤ S := zero_le_one.trans S1
  have xs : X ≤ (s : ℝ) := Nat.le_ceil X
  have half : (1/2 : ℝ) ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have ds : 2*S ≤ (s : ℝ) := by
    refine le_trans ?_ xs
    dsimp [X]
    nlinarith only [mul_nonneg (show 0 ≤ (a:ℝ)*(c+2) by positivity) S0]
  have depth : (Nat.log 2 m : ℝ) ≤ 2*S := by
    have pow : (2 : ℝ) ^ Nat.log 2 m ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 mpos.ne'
    have h := log_le_log (by positivity) pow
    rw [log_pow] at h
    have small := (log_le_log (Nat.cast_pos.2 mpos) (by linarith [Nat.cast_nonneg (α := ℝ) m] : (m : ℝ) ≤ 2*(m : ℝ))).trans
      (periodSmoothSize_log_le mpos hb)
    have low := mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (Nat.log 2 m))
    linarith only [h,small,low]
  refine ⟨s, by exact_mod_cast depth.trans ds,?_,?_⟩
  · have upper := (Nat.ceil_lt_add_one (show 0 ≤ X by dsimp [X]; positivity)).le
    dsimp [s,X] at upper
    push_cast
    nlinarith only [upper,S1]
  · intro M hM
    have m2 : (M : ℝ)+2 ≤ exp ((c+2)*S) := by
      have ec : 1 ≤ exp (c*S) := one_le_exp (by positivity)
      have extra : (3:ℝ) ≤ exp (2*S) := (show 3 ≤ 2*S+1 by linarith).trans (add_one_le_exp _)
      calc
        _ ≤ 3*exp (c*S) := by linarith
        _ ≤ exp (2*S)*exp (c*S) := mul_le_mul_of_nonneg_right extra (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; ring
    have hlog : (a:ℝ)*((c+2)*S) ≤ (s:ℝ)*log 2 := by
      calc
        _ ≤ (s:ℝ)/2 := by dsimp [X] at xs; nlinarith only [xs,S0]
        _ ≤ _ := by simpa only [div_eq_mul_inv,one_div,one_mul] using
          (mul_le_mul_of_nonneg_left half (Nat.cast_nonneg s))
    have hExp : ((M:ℝ)+2)^a ≤ (2:ℝ)^s := by
      calc
        _ ≤ exp ((c+2)*S)^a := pow_le_pow_left₀ (by positivity) m2 _
        _ = exp ((a:ℝ)*((c+2)*S)) := (exp_nat_mul _ _).symm
        _ ≤ exp ((s:ℝ)*log 2) := exp_le_exp.mpr hlog
        _ = _ := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast hExp

end PrimeFiltration
