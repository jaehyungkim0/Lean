import SubexponentialFiltration.BinarySchedule

namespace SubexponentialFiltration

open scoped ENNReal

private theorem ofReal_fraction (x y : ℕ) (h : 0 < y) :
    ENNReal.ofReal ((x : ℝ)/y) = (x : ℝ≥0∞)/y := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr h), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- A common length for the bounded retry loops at a binary node. -/
def binaryAttempts (J : ℕ) : ℕ := 64*(J+1)

theorem binaryAttempts_failure {J : ℕ} {ε : ℝ≥0∞} (he : ε ≤ 1/8) :
    ((2*J+1 : ℕ) : ℝ≥0∞)*(1/2)^binaryAttempts J +
      ((J-1 : ℕ) : ℝ≥0∞)*(3/4+ε)^binaryAttempts J +
      (J : ℕ)*(1/4 : ℝ≥0∞)^binaryAttempts J ≤ 1/8 := by
  let v : ℝ≥0∞ := 7/8
  have vEq : ENNReal.ofReal (7/8 : ℝ) = v := ofReal_fraction 7 8 (by decide)
  have f (a b : ℕ) (h : 0 < b) := ofReal_fraction a b h
  have f3_4 : ENNReal.ofReal (3/4 : ℝ) = (3/4 : ℝ≥0∞) := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using f 3 4 (by decide)
  have f1_2 : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using f 1 2 (by decide)
  have f1_4 : ENNReal.ofReal (1/4 : ℝ) = (1/4 : ℝ≥0∞) := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using f 1 4 (by decide)
  have f1_8 : ENNReal.ofReal (1/8 : ℝ) = (1/8 : ℝ≥0∞) := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using f 1 8 (by decide)
  have f1_64 : ENNReal.ofReal (1/64 : ℝ) = (1/64 : ℝ≥0∞) := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using f 1 64 (by decide)
  have fr : (3/4 : ℝ≥0∞)+1/8 = v := by
    rw [← f3_4,← f1_8,← vEq,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have hv : (3/4 : ℝ≥0∞)+ε ≤ v := (add_le_add_right he (3/4)).trans_eq fr
  have h12 : (1/2 : ℝ≥0∞) ≤ v := by
    rw [← f1_2,← vEq]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h14 : (1/4 : ℝ≥0∞) ≤ v := by
    rw [← f1_4,← vEq]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have small : v^64 ≤ 1/64 := by
    rw [← vEq,← f1_64,← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have smallHalf : (1/64 : ℝ≥0∞) ≤ 1/2 := by
    rw [← f1_64,← f1_2]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have budget : v^binaryAttempts J ≤ (1/64 : ℝ≥0∞) * ((1/2 : ℝ≥0∞)^J) := by
    rw [binaryAttempts,pow_mul,pow_succ']
    apply mul_le_mul' small
    exact pow_le_pow_left' (small.trans smallHalf) _
  have p : (J : ℝ≥0∞) * ((1/2 : ℝ≥0∞)^J) ≤ 1 := by
    have h : J ≤ 2^J := (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le
    have hR : (J : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^J := by exact_mod_cast h
    refine (mul_le_mul' hR le_rfl).trans_eq ?_
    rw [← mul_pow]
    have he : (2 : ℝ≥0∞)*(1/2)=1 := by
      have f2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
      rw [← f1_2,← f2,← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [he,one_pow]
  have cOne : (1/2 : ℝ≥0∞)^J ≤ 1 := by
    exact pow_le_one₀ (by simp) (by
      rw [← f1_2,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by norm_num))
  have jcut : (((J-1 : ℕ) : ℝ≥0∞)) ≤ J := by exact_mod_cast Nat.sub_le J 1
  have sum : (((2*J+1 : ℕ) : ℝ≥0∞)+(J-1 : ℕ)+J) ≤ 4*(J : ℝ≥0∞)+1 := by
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    have le : 2*(J : ℝ≥0∞)+1 + ((J-1 : ℕ) : ℝ≥0∞)+J ≤ 2*(J : ℝ≥0∞)+1+J+J := by gcongr
    exact le.trans_eq (show 2*(J : ℝ≥0∞)+1+J+J = 4*(J : ℝ≥0∞)+1 by ring)
  calc
    _ ≤ (((2*J+1 : ℕ) : ℝ≥0∞)+(J-1 : ℕ)+J)*v^binaryAttempts J := by
      rw [add_mul,add_mul]
      exact add_le_add (add_le_add (mul_le_mul' le_rfl (pow_le_pow_left' h12 _))
        (mul_le_mul' le_rfl (pow_le_pow_left' hv _))) (mul_le_mul' le_rfl (pow_le_pow_left' h14 _))
    _ ≤ (4*(J : ℝ≥0∞)+1)*((1/64 : ℝ≥0∞)*((1/2 : ℝ≥0∞)^J)) := mul_le_mul' sum budget
    _ = (1/64 : ℝ≥0∞)*(4*((J : ℝ≥0∞)*((1/2 : ℝ≥0∞)^J))+((1/2 : ℝ≥0∞)^J)) := by ring
    _ ≤ (1/64 : ℝ≥0∞)*(4*1+1) := by gcongr
    _ ≤ _ := by
      rw [← f1_64,← f1_8]
      have e : 4*(1 : ℝ≥0∞)+1 = ENNReal.ofReal 5 := by norm_num
      rw [e,← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)

end SubexponentialFiltration
