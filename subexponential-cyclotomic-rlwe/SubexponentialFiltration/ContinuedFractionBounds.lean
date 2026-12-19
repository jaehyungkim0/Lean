import SubexponentialFiltration.ContinuedFractionFuel
import Mathlib.Algebra.Order.Group.Unbundled.Int

namespace SubexponentialFiltration

private theorem tail_den_le (q : ℚ) : ((Int.fract q)⁻¹).den ≤ q.den := by
  have fden : (Int.fract q).den = q.den := Rat.sub_intCast_den _ _
  by_cases zero : Int.fract q = 0
  · simpa only [zero,inv_zero,Rat.den_zero] using (show 1 ≤ q.den from q.pos)
  · rw [Rat.den_inv_of_ne_zero zero]
    have numpos := Rat.num_nonneg.mpr (Int.fract_nonneg q)
    have numlt : (Int.fract q).num < q.den := by
      have h := Int.fract_lt_one q
      rw [← Rat.num_div_den (Int.fract q), fden, div_lt_one (by exact_mod_cast q.pos)] at h
      exact_mod_cast h
    omega

theorem ratInv_num_bound (q : ℚ) : |(q⁻¹).num| ≤ (q.den : ℤ) := by
  rw [Rat.num_inv, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  rw [mul_comm]
  apply mul_le_of_le_one_right (Int.natCast_nonneg _)
  rcases Int.sign_trichotomy q.num with h | h | h <;> simp [h]

theorem ratInv_den_bound (q : ℚ) : ((q⁻¹).den : ℤ) ≤ max 1 |q.num| := by
  by_cases h : q = 0
  · simp [h]
  · rw [Rat.den_inv_of_ne_zero h, Int.natCast_natAbs]
    exact le_max_right _ _

theorem continuedFractionTail_bound {q : ℚ} {B : ℤ} (cap : (q.den : ℤ) ≤ B) :
    |((Int.fract q)⁻¹).num| ≤ B ∧ (((Int.fract q)⁻¹).den : ℤ) ≤ B := by
  constructor
  · exact (ratInv_num_bound _).trans (by simpa only [Int.fract,Rat.sub_intCast_den] using cap)
  · exact (Int.ofNat_le.mpr (tail_den_le q)).trans cap

theorem continuedFractionFloor_bound (q : ℚ) : |⌊q⌋| ≤ |q.num| := by
  rw [Rat.floor_def']
  exact Int.abs_ediv_le_abs _ _

private theorem integer_add_den (a : ℤ) (q : ℚ) : ((a : ℚ)+q).den = q.den := by
  rw [add_comm, ← sub_neg_eq_add, ← Int.cast_neg, Rat.sub_intCast_den]

private theorem integer_add_num (a : ℤ) (q : ℚ) : ((a : ℚ)+q).num = a * q.den + q.num := by
  have ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have h := Rat.num_div_den ((a : ℚ)+q)
  rw [integer_add_den] at h
  have hn := (div_eq_iff ne).mp h
  have hq := (div_eq_iff ne).mp (Rat.num_div_den q)
  have eq : (((a : ℚ)+q).num : ℚ) = (a : ℚ)*q.den+q.num := by
    rw [hn,add_mul,← hq]
  exact_mod_cast eq

theorem continuedFractionRebuild_bound {a B L : ℤ} {q : ℚ}
    (ha : |a| ≤ B) (one : 1 ≤ L) (hn : |q.num| ≤ L) (hd : (q.den : ℤ) ≤ L) :
    |((a : ℚ)+q⁻¹).num| ≤ (B+1)*L ∧ (((a : ℚ)+q⁻¹).den : ℤ) ≤ (B+1)*L := by
  have cap := (ratInv_den_bound q).trans (max_le one hn)
  have B0 := (abs_nonneg a).trans ha
  constructor
  · rw [integer_add_num]
    calc
      _ ≤ |a*(↑q⁻¹.den : ℤ)| + |q⁻¹.num| := abs_add_le _ _
      _ ≤ B*L + L := by
        rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
        exact add_le_add (mul_le_mul ha cap (Int.natCast_nonneg _) B0)
          ((ratInv_num_bound q).trans hd)
      _ = _ := by ring
  · rw [integer_add_den]
    exact cap.trans (by nlinarith only [mul_nonneg B0 (show 0 ≤ L by omega)])

end SubexponentialFiltration
