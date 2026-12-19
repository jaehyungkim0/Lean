import PrimeFiltration.PeriodImprovementOuterThreshold

namespace PrimeFiltration.OneField

open QL
open scoped ENNReal

/-- Choose a logarithmic number of retries for each outer round. -/
def periodImprovementOuterAttempts (s stop : ℚ) : ℕ :=
  (periodImprovementScaleMeasure s stop + 1).size + 3

theorem periodImprovementOuterAttempts_poly {Γ : Ctx} {s stop : Γ.ι → ℚ}
    (hs : Poly Γ s) (hStop : Poly Γ stop) :
    PolyU Γ fun i => periodImprovementOuterAttempts (s i) (stop i) :=
  ((periodImprovementScaleMeasure_poly hs hStop).toPoly.nat_add (Poly.const 1)).un_size.un_add
    (Poly.un_const 3)

theorem periodImprovementOuterAttempts_spec (s stop : ℚ) :
    (periodImprovementScaleMeasure s stop + 1 : ℝ≥0∞) *
        (1/8+1/8)^periodImprovementOuterAttempts s stop ≤ 1/8 := by
  let d := periodImprovementScaleMeasure s stop + 1
  let m := d.size
  have db : (d : ℝ) ≤ 2^m := by exact_mod_cast (Nat.lt_size_self d).le
  have h : (d : ℝ)*(1/4)^periodImprovementOuterAttempts s stop ≤ 1/8 := by
    change (d : ℝ)*(1/4)^(m+3) ≤ 1/8
    calc
      _ ≤ (2 : ℝ)^m*(1/2)^(m+3) := by gcongr; norm_num
      _ = (1/8 : ℝ) := by
        rw [pow_add, ← mul_assoc, ← mul_pow]
        norm_num
  have a : ENNReal.ofReal (1/4 : ℝ) = 1/8+1/8 := by
    rw [show (1/4 : ℝ) = 1/8+1/8 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
  have b : ENNReal.ofReal (1/8 : ℝ) = 1/8 := by
    norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num), a, b] at h'
  simpa only [d, Nat.cast_add, Nat.cast_one] using h'

end PrimeFiltration.OneField
