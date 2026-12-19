import PrimeFiltration.PeriodProjectionTrial

namespace PrimeFiltration.OneField
open QL

private def sketchLossScale (p n r : ℕ) (G M : ℚ) : ℚ :=
  p * (n * ((r : ℚ) * G + 1 + 3*r) + 1) * M

/-- Use a dyadic mesh and a matching dyadic accuracy target. The input
bounds are for the comparison metric and the unit-vector coordinate norm. -/
def sketchBudgetExponent (p n r : ℕ) (G M loss : ℚ) : ℕ :=
  (⌈sketchLossScale p n r G M / loss⌉.toNat).log2 + 1

theorem sketchBudgetExponent_poly {Γ : Ctx} {p n r : Γ.ι → ℕ} {G M loss : Γ.ι → ℚ}
    (hp : Poly Γ p) (hn : Poly Γ n) (hr : Poly Γ r) (hG : Poly Γ G)
    (hM : Poly Γ M) (hLoss : Poly Γ loss) :
    PolyU Γ fun i => sketchBudgetExponent (p i) (n i) (r i) (G i) (M i) (loss i) := by
  have d : Poly Γ fun i => sketchLossScale (p i) (n i) (r i) (G i) (M i) := by
    unfold sketchLossScale
    poly
  exact ((d.rat_div hLoss).rat_ceil.int_toNat.un_log2).un_add (Poly.un_const 1)

/-- If all the unit vectors have coordinate one-norm at most `M`, the
written precision and grid imply the evaluation-loss budget for the trial. -/
theorem sketchBudgetExponent_correct (p n r : ℕ) (G M loss : ℚ)
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hLoss : 0 < loss) {x : ℝ} (hx : 0 ≤ x) (upper : x ≤ (M : ℝ)) :
    let q := sketchBudgetExponent p n r G M loss
    let Q := 2^q
    ((p : ℝ) * ((n : ℝ) * ((2⁻¹ : ℝ)^q * (√((r : ℝ)*(G : ℝ)) + r) +
      2 * ((r : ℝ) * (2⁻¹ : ℝ)^q))) + (p : ℝ) / (2 * (Q : ℕ))) * x ≤ (loss : ℝ) := by
  let D := sketchLossScale p n r G M
  let q := sketchBudgetExponent p n r G M loss
  let w := (2⁻¹ : ℝ)^q
  have D0 : 0 ≤ D := by dsimp [D, sketchLossScale]; positivity
  have t0 : 0 ≤ D / loss := div_nonneg D0 hLoss.le
  let c := ⌈D / loss⌉
  have c0 : 0 ≤ c := Int.ceil_nonneg t0
  have logBound : c.toNat ≤ 2^q := by
    by_cases zero : c.toNat = 0
    · simp only [zero, Nat.zero_le]
    · exact ((Nat.log2_lt zero).1 (Nat.lt_succ_self _)).le
  have ceilBound : D / loss ≤ (2^q : ℕ) := by
    refine (Int.le_ceil _).trans ?_
    change (c : ℚ) ≤ _
    rw [← Int.toNat_of_nonneg c0, Int.cast_natCast]
    exact_mod_cast logBound
  have lossR : (0 : ℝ) < loss := by exact_mod_cast hLoss
  have castD : (D : ℝ) ≤ (2 : ℝ)^q * loss := by
    apply (div_le_iff₀ lossR).1
    exact_mod_cast ceilBound
  have w0 : 0 ≤ w := by dsimp [w]; positivity
  have root : √((r : ℝ)*(G : ℝ)) ≤ (r : ℝ)*(G : ℝ) + 1 := by
    have hx : 0 ≤ (r : ℝ)*(G : ℝ) := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hG)
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [sq_nonneg ((r : ℝ)*(G : ℝ))]
  have grid : (p : ℝ) / (2 * ((2^q : ℕ) : ℝ)) = (p : ℝ) * (w / 2) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat, w, inv_pow]
    ring
  have error :
      ((p : ℝ) * ((n : ℝ) * (w * (√((r : ℝ)*(G : ℝ)) + r) + 2 * ((r : ℝ)*w))) +
        (p : ℝ) * (w / 2)) ≤ w * (p : ℝ) * ((n : ℝ) * ((r : ℝ) * G + 1 + 3*r) + 1) := by
    calc
      _ ≤ (p : ℝ) * ((n : ℝ) * (w * ((r : ℝ)*G + 1 + r) + 2*((r : ℝ)*w))) +
          (p : ℝ) * w := by
        apply add_le_add
        · gcongr
        · exact mul_le_mul_of_nonneg_left (div_le_self w0 (by norm_num)) (by positivity)
      _ = _ := by ring
  change ((p : ℝ) * _ + (p : ℝ) / (2 * ((2^q : ℕ) : ℝ))) * x ≤ _
  rw [grid]
  refine (mul_le_mul error upper hx (by positivity)).trans ?_
  change _ ≤ (loss : ℝ)
  have eq : w * (p : ℝ) * ((n : ℝ) * ((r : ℝ) * (G : ℝ) + 1 + 3*r) + 1) * (M : ℝ) = w * (D : ℝ) := by
    simp only [D, sketchLossScale, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
    ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_left castD w0).trans_eq ?_
  dsimp [w]
  rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end PrimeFiltration.OneField
