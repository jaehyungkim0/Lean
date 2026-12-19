import PrimeFiltration.PeriodLatticeRoundingLaw
import PrimeFiltration.PeriodRootTolerance

namespace PrimeFiltration.OneField
open QL RankOne

/-- Compute a rational rounding tolerance with the sharp logarithmic
dependence on the number of norming tests. -/
def writtenRoundingTolerance (p n m : ℕ) (ε s : ℚ) : ℚ :=
  8 * (p : ℚ) * n * ε * rootAbove ((periodRootLog (n*m) : ℚ) * s) 2 1

theorem writtenRoundingTolerance_poly {Γ : Ctx} {p n m : Γ.ι → ℕ} {ε s : Γ.ι → ℚ}
    (hp : Poly Γ p) (hn : Poly Γ n) (hm : Poly Γ m) (hε : Poly Γ ε) (hs : Poly Γ s) :
    Poly Γ fun i => writtenRoundingTolerance (p i) (n i) (m i) (ε i) (s i) := by
  have lg : Poly Γ fun i => periodRootLog (n i * m i) :=
    ((Poly.const 20).nat_mul (hn.nat_mul hm)).nat_log2.nat_add (Poly.const 1)
  have root := Poly.rootAbove (lg.rat_natCast.rat_mul hs) (Poly.un_const 2) (Poly.const 1)
  exact ((((Poly.const (8 : ℚ)).rat_mul hp.rat_natCast).rat_mul hn.rat_natCast).rat_mul hε).rat_mul root

theorem writtenRoundingTolerance_spec (p n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    {ε s : ℚ} (hε : 0 ≤ ε) (hs : 0 < s) :
    let ρ := writtenRoundingTolerance p n m ε s
    latticeRoundingTheta p n m * Real.sqrt s * ε ≤ ρ ∧
      (ρ : ℝ) ≤ 16 * p * n * Real.sqrt (periodRootLog (n*m)) * Real.sqrt s * ε := by
  let L := periodRootLog (n*m)
  let q : ℚ := L * s
  let root := rootAbove q 2 1
  have hl : 0 < L := by simp [L, periodRootLog]
  have qpos : (0 : ℝ) < q := by exact_mod_cast (mul_pos (by exact_mod_cast hl : (0 : ℚ) < L) hs)
  have bounds := rootAbove_spec (Real.sqrt_pos.2 qpos) (a := 2) (p := 1)
    (by decide) (by decide) (Real.sq_sqrt qpos.le)
  have qcast : (q : ℝ) = (L : ℝ) * (s : ℝ) := by simp [q]
  have sqrt_eq : Real.sqrt q = Real.sqrt (L : ℝ) * Real.sqrt s := by
    rw [qcast, Real.sqrt_mul (by positivity)]
  have log_le : Real.log (20 * n * m) ≤ L := by
    simpa only [Nat.cast_mul, mul_assoc] using periodRootLog_le (n*m) (Nat.mul_pos hn hm)
  have factor : (0 : ℝ) ≤ 8 * (p : ℝ) * n * (ε : ℝ) := by positivity
  have roots_ge : Real.sqrt (Real.log (20 * n * m)) * Real.sqrt s ≤ (root : ℝ) := by
    apply le_trans _ bounds.1.le
    rw [sqrt_eq]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt log_le) (Real.sqrt_nonneg _)
  have roots_le : (root : ℝ) ≤ 2 * (Real.sqrt (L : ℝ) * Real.sqrt s) := by
    simpa only [sqrt_eq, Nat.cast_one, div_one, one_add_one_eq_two] using bounds.2
  change _ ≤ ((8 * (p : ℚ) * n * ε * root : ℚ) : ℝ) ∧
    ((8 * (p : ℚ) * n * ε * root : ℚ) : ℝ) ≤ _
  push_cast
  constructor
  · have scaled := mul_le_mul_of_nonneg_left roots_ge factor
    unfold latticeRoundingTheta
    convert scaled using 1; ring
  · have scaled := mul_le_mul_of_nonneg_left roots_le factor
    convert scaled using 1; ring

end PrimeFiltration.OneField
