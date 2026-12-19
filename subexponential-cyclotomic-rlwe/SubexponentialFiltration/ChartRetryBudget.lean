import SubexponentialFiltration.ChartPacket

namespace SubexponentialFiltration

open scoped ENNReal

def chartRetryCount (m p depth : ℕ) : ℕ :=
  (8*(m.totient*((depth+1)*p+1))).log2+1

theorem chartRetryCount_budget (m p depth : ℕ) :
    ((m.totient : ℝ≥0∞) * (((depth+1)*p+1 : ℕ) : ℝ≥0∞))*(1/4)^chartRetryCount m p depth ≤ 1/8 := by
  let b := m.totient*((depth+1)*p+1)
  let j := chartRetryCount m p depth
  have bound : 8*b ≤ 4^j := by
    by_cases z : 8*b = 0
    · simp [z]
    · have h := (Nat.log2_lt z).mp (Nat.lt_succ_self (8*b).log2)
      exact h.le.trans (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 4) j)
  have bd : (8 : ℝ≥0∞)*(b : ℝ≥0∞) ≤ 4^j := by exact_mod_cast bound
  have nm : (4 : ℝ≥0∞) ≠ 0 := by norm_num
  have nt : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have mul := mul_le_mul' bd (le_refl ((1/4 : ℝ≥0∞)^j))
  have cancel : (4 : ℝ≥0∞)^j*(1/4)^j = 1 := by
    rw [← mul_pow]
    norm_num [ENNReal.div_eq_inv_mul,ENNReal.mul_inv_cancel nm nt]
  rw [cancel,mul_assoc] at mul
  have le : (b : ℝ≥0∞)*(1/4)^j ≤ 1/8 := (ENNReal.le_div_iff_mul_le
    (.inl (by norm_num : (8 : ℝ≥0∞) ≠ 0)) (.inl (by norm_num : (8 : ℝ≥0∞) ≠ ⊤))).mpr
    (by simpa only [mul_comm (8 : ℝ≥0∞)] using mul)
  simpa only [b,j,Nat.cast_mul] using le

end SubexponentialFiltration
