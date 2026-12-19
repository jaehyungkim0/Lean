import PrimeFiltration.PeriodImprovementComplete

namespace PrimeFiltration.OneField

open QL
open scoped ENNReal

/-- Enough retries for failure probability at most one eighth after
all possible strict rank decreases. -/
def periodImprovementAttempts (r n : ℕ) : ℕ :=
  32 * ((r*n+1).size + 3)

theorem periodImprovementAttempts_poly {Γ : Ctx} {r n : Γ.ι → ℕ}
    (hr : Poly Γ r) (hn : Poly Γ n) : PolyU Γ fun i => periodImprovementAttempts (r i) (n i) :=
  (Poly.un_const 32).un_mul (((hr.nat_mul hn).nat_add (Poly.const 1)).un_size.un_add (Poly.un_const 3))

theorem periodImprovementAttempts_spec (r n : ℕ) :
    ((r*n : ℕ)+1 : ℝ≥0∞) * (31/32)^periodImprovementAttempts r n ≤ 1/8 := by
  let d := r*n+1
  let m := d.size
  have db : (d : ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_size_self d).le
  have decay : (31/32 : ℝ)^32 ≤ 1/2 := by norm_num
  have h : (d : ℝ)*(31/32)^periodImprovementAttempts r n ≤ 1/8 := by
    change (d : ℝ)*(31/32)^(32*(m+3)) ≤ 1/8
    rw [pow_mul]
    calc
      _ ≤ (2 : ℝ)^m*(1/2)^(m+3) := by gcongr
      _ = (1/8 : ℝ) := by
        rw [pow_add, ← mul_assoc, ← mul_pow]
        norm_num
  have a : ENNReal.ofReal (31/32 : ℝ) = 31/32 := by
    norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32)]
  have b : ENNReal.ofReal (1/8 : ℝ) = 1/8 := by
    norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), a, b] at h'
  simpa only [d, Nat.cast_add, Nat.cast_one] using h'

end PrimeFiltration.OneField
