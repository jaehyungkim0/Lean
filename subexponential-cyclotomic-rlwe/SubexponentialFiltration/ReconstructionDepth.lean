import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace SubexponentialFiltration

/-- Use a precision that works for every rational split prime, without
dividing binary logarithms or looking for the first adequate modulus. -/
def reconstructionDepth (H : ℕ) : ℕ := 2*(H.log2+1)+1

theorem reconstructionDepth_modulus {p H : ℕ} (hp : 2 ≤ p) :
    2*H^2 < p^(reconstructionDepth H+1) := by
  have big : H < 2^(H.log2+1) := by
    by_cases z : H = 0
    · simp [z]
    · exact (Nat.log2_lt z).mp (Nat.lt_succ_self _)
  have nbig := Nat.pow_lt_pow_left big (by decide : 2 ≠ 0)
  calc
    _ < 2 * (2^(H.log2+1))^2 := Nat.mul_lt_mul_of_pos_left nbig (by decide)
    _ = 2^(reconstructionDepth H) := by rw [reconstructionDepth,← pow_mul,← pow_succ',Nat.mul_comm]
    _ ≤ p^(reconstructionDepth H+1) :=
      (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega : 0 < p) (Nat.le_succ _))

end SubexponentialFiltration
