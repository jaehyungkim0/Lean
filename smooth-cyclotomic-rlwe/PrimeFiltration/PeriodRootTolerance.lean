import PrimeFiltration.PeriodRankOneRootTrial
import QL.Data.Number.Root
import QL.Num.Rat.Root

namespace PrimeFiltration.RankOne
open QL Module NumberField Matrix

/-- A binary upper bound for the logarithm in the all-place Gaussian tail. -/
def periodRootLog (n : ℕ) : ℕ := (20*n).log2 + 1

/-- A rational upper approximation to the Gaussian deviation needed
for a scalar square-root step. -/
def periodRootTolerance (p n : ℕ) (s : ℚ) : ℚ :=
  8 * (p : ℚ) * n * rootAbove ((periodRootLog n : ℚ)*s) 2 1

theorem periodRootTolerance_poly {Γ : Ctx} {p n : Γ.ι → ℕ} {s : Γ.ι → ℚ}
    (hp : Poly Γ p) (hn : Poly Γ n) (hs : Poly Γ s) :
    Poly Γ fun i => periodRootTolerance (p i) (n i) (s i) := by
  have log := ((Poly.const 20).nat_mul hn).nat_log2.nat_add (Poly.const 1)
  have arg := log.rat_natCast.rat_mul hs
  have root := Poly.rootAbove arg (Poly.un_const 2) (Poly.const 1)
  exact (((Poly.const (8 : ℚ)).rat_mul hp.rat_natCast).rat_mul hn.rat_natCast).rat_mul root

theorem periodRootLog_le (n : ℕ) (hn : 0 < n) :
    Real.log (20 * (n : ℝ)) ≤ periodRootLog n := by
  have posN : 20*n ≠ 0 := by positivity
  have nat := ((Nat.log2_lt posN).1 (Nat.lt_succ_self _)).le
  have real : 20*(n : ℝ) ≤ (2 : ℝ)^periodRootLog n := by exact_mod_cast nat
  refine (Real.log_le_log (by positivity) real).trans ?_
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])

theorem periodRootTolerance_spec (p n : ℕ) (hp : 0 < p) (hn : 0 < n) {s : ℚ} (hs : 0 < s) :
    let ρ := periodRootTolerance p n s
    0 < ρ ∧
      Real.log (20 * (n : ℝ)) * (n : ℝ) * (64*(p : ℝ)^2*n*(s : ℝ)) ≤ (ρ : ℝ)^2 ∧
      (20*ρ : ℚ) ≤ 320 * (p : ℝ) * n * √(periodRootLog n : ℝ) * √(s : ℝ) := by
  let L := periodRootLog n
  let q : ℚ := (L : ℚ)*s
  let root := rootAbove q 2 1
  let ρ := periodRootTolerance p n s
  have Lpos : 0 < L := by dsimp [L, periodRootLog]; omega
  have qpos : 0 < q := mul_pos (by exact_mod_cast Lpos) hs
  have qposR : (0 : ℝ) < q := Rat.cast_pos.2 qpos
  have root_bound := rootAbove_spec (Real.sqrt_pos.2 qposR) (a := 2) (p := 1)
    (by decide) (by decide) (Real.sq_sqrt qposR.le)
  have rootPos : 0 < root := rootAbove_pos _ _ (by decide)
  have rpos : 0 < ρ :=
    mul_pos (mul_pos (mul_pos (by norm_num) (by exact_mod_cast hp)) (by exact_mod_cast hn)) rootPos
  refine ⟨rpos, ?_, ?_⟩
  · have sqBound : (q : ℝ) ≤ (root : ℝ)^2 := by
      rw [← Real.sq_sqrt qposR.le]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) root_bound.1.le 2
    have qEq : (q : ℝ) = (L : ℝ)*(s : ℝ) := by simp [q]
    have bound : Real.log (20*(n : ℝ)) * (s : ℝ) ≤ (root : ℝ)^2 := by
      rw [qEq] at sqBound
      exact (mul_le_mul_of_nonneg_right (periodRootLog_le n hn) (Rat.cast_nonneg.2 hs.le)).trans sqBound
    have positiveFactor : (0 : ℝ) ≤ 64*(p : ℝ)^2*(n : ℝ)^2 := by positivity
    have scaled := mul_le_mul_of_nonneg_right bound positiveFactor
    change _ ≤ ((8 * (p : ℚ) * n * root : ℚ) : ℝ)^2
    push_cast
    convert scaled using 1 <;> ring
  · have qEq : √(q : ℝ) = √(L : ℝ)*√(s : ℝ) := by
      rw [show (q : ℝ) = (L : ℝ)*(s : ℝ) by simp [q], Real.sqrt_mul (by positivity)]
    have bound : (root : ℝ) ≤ 2 * (√(L : ℝ)*√(s : ℝ)) := by
      simpa only [qEq, Nat.cast_one, div_one, one_add_one_eq_two] using root_bound.2
    have scaled := mul_le_mul_of_nonneg_left bound (by positivity : (0 : ℝ) ≤ 160*(p : ℝ)*n)
    change ((20 * (8 * (p : ℚ) * n * root) : ℚ) : ℝ) ≤ _
    push_cast
    convert scaled using 1 <;> ring

/-- The update does not introduce new denominator factors. -/
theorem periodRootTolerance_den_dvd (p n : ℕ) (s : ℚ) :
    (20 * periodRootTolerance p n s : ℚ).den ∣ s.den := by
  let q : ℚ := (periodRootLog n : ℚ)*s
  have qden : q.den ∣ s.den := by
    simpa only [Rat.den_natCast, one_mul] using Rat.mul_den_dvd (periodRootLog n : ℚ) s
  have rootden : (rootAbove q 2 1).den ∣ q.den := by
    let a : ℕ := (2 : ℕ).nthRoot ⌊q * (q.den * 1 : ℕ)^2⌋₊ + 1
    have eq : rootAbove q 2 1 = (a : ℚ) / (q.den : ℚ) := by simp only [rootAbove, a, Nat.mul_one]
    rw [eq, show (a : ℚ) / (q.den : ℚ) = Rat.divInt (a : ℤ) (q.den : ℤ) by
      simp only [Rat.divInt_eq_div, Int.cast_natCast]]
    exact_mod_cast Rat.den_dvd (a : ℤ) (q.den : ℤ)
  have eq : 20 * periodRootTolerance p n s = (160*p*n : ℕ) * rootAbove q 2 1 := by
    push_cast
    simp only [periodRootTolerance, q]
    ring
  rw [eq]
  have h : (((160*p*n : ℕ) : ℚ) * rootAbove q 2 1).den ∣ (rootAbove q 2 1).den := by
    simpa only [Rat.den_natCast, one_mul] using Rat.mul_den_dvd (160*p*n : ℕ) (rootAbove q 2 1)
  exact h.trans (rootden.trans qden)

end PrimeFiltration.RankOne
