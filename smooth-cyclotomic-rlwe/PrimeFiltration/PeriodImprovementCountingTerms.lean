import PrimeFiltration.PeriodImprovementMeanValue
import PrimeFiltration.PeriodImprovementCountingLine
import QL.Num.Logs.Basic

namespace PrimeFiltration.OneField

open QL Real NumberField Module
open scoped ENNReal

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable {s th B w : ℝ} {c : 𝓞 E}

omit [IsTotallyReal E] in
theorem periodPlaneCountTerm_le (hs : 0 < s) (hth : 0 < th) (hc : (c : E) ≠ 0)
    {vWidths : Place E → ℝ} (hwidth : ∀ v : Place E, th/(s*|v c|) ≤ vWidths v)
    (t : E) (z : 𝓞 E) :
    periodPlaneCountTerm (s^2) th t c z ≤
      ENNReal.ofReal (exp (-π*mean (fun v : Place E => (v c)^2/(s*th)^2))) *
        ENNReal.ofReal (periodShearGamma vWidths fun v => v (t-(z : E)/c)) := by
  rw [periodPlaneCountTerm, ite_eq_right hc, ← ENNReal.ofReal_mul (exp_pos _).le, periodShearGamma,
    ← exp_add, ← mul_add, ← mean_add, div_eq_inv_mul, ← mean_mul_left]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonpos_left (mean_le_mean fun v => ?_)
    (neg_nonpos.2 pi_pos.le)))
  have c_ne : v c ≠ 0 := (map_ne_zero v).2 hc
  have le := hwidth v
  calc
    _ ≤ (v c)^2/(s*th)^2 + v (t-(z : E)/c)^2/(th/(s*|v c|))^2 := by gcongr
    _ = _ := by
      rw [div_pow th, mul_pow s |v c|, sq_abs, map_sub, map_div₀]
      field

theorem periodPlaneCountWidths_le (hs : 0 < s) (hth : 0 < th) (hc : (c : E) ≠ 0)
    (hw : 0 ≤ w) (hB0 : 0 < B) (hB : √(finrank ℚ E : ℝ)*s^2*w ≤ B) :
    (∏ v : Place E, |v c|) * ∏ v : Place E, max (B*th/(s*|v c|)) w ≤
      (B*th/s)^(finrank ℚ E) * exp ((mean fun v : Place E => (v c)^2/(s*th)^2)/2) := by
  have prod_eq : (∏ v : Place E, |v c|) * ∏ v : Place E, max (B*th/(s*|v c|)) w =
      (B*th/s)^(finrank ℚ E) * ∏ v : Place E, max 1 (s*|v c| * w/(B*th)) := by
    rw [← card_place (𝕜 := ℝ) (E := E), ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have abs_pos : 0 < |v c| := abs_pos.2 ((map_ne_zero v).2 hc)
    rw [mul_max_of_nonneg _ _ abs_pos.le, mul_max_of_nonneg _ _ (by positivity)]
    congr 1 <;> field_simp
  have max_le_exp (x : ℝ) : max 1 x ≤ exp (x^2/2) :=
    max_le (one_le_exp (by positivity)) (by nlinarith [add_one_le_exp (x^2/2), sq_nonneg (x-1)])
  have Npos : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos
  have width_le : s^2*w^2/B^2 ≤ 1/((finrank ℚ E : ℝ)*s^2) := by
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ √(finrank ℚ E : ℝ)*s^2*w) hB 2
    rw [mul_pow, mul_pow, sq_sqrt Npos.le] at sq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    ring_nf at sq ⊢
    exact sq
  rw [prod_eq, mean, Finset.sum_div, Finset.sum_div, exp_sum]
  gcongr with v
  refine (max_le_exp _).trans (exp_le_exp.2 ?_)
  calc
    _ = s^2*w^2/B^2*(v c^2/th^2)/2 := by rw [← sq_abs (v c)]; field_simp
    _ ≤ 1/((finrank ℚ E : ℝ)*s^2)*(v c^2/th^2)/2 := by gcongr
    _ = _ := by field_simp

end PrimeFiltration.OneField
