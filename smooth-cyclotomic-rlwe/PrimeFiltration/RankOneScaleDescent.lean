import PrimeFiltration.PeriodLineMajorization

namespace PrimeFiltration.RankOne
open QL Real

/-- The number of square-root steps for the high tensor-power seed. -/
def periodSeedDepth (p n : ℕ) : ℕ := (n+2*p).log2 + 1

theorem periodSeedDepth_poly {Γ : Ctx} {p n : Γ.ι → ℕ} (hp : Poly Γ p) (hn : Poly Γ n) :
    PolyU Γ fun i => periodSeedDepth (p i) (n i) :=
  (hn.nat_add ((Poly.const 2).nat_mul hp)).un_log2.un_add (Poly.un_const 1)

/-- The dyadic seed exponent is large enough to absorb the LLL loss, and
is linear in the degree and conductor. -/
theorem periodSeedDepth_spec (p n : ℕ) (hp : 0 < p) :
    n+2*p ≤ 2^(periodSeedDepth p n) ∧ 2^(periodSeedDepth p n) ≤ 2*(n+2*p) := by
  have pos : n+2*p ≠ 0 := by omega
  constructor
  · exact ((Nat.log2_lt pos).1 (Nat.lt_succ_self _)).le
  · rw [periodSeedDepth, pow_succ, mul_comm (2^((n+2*p).log2))]
    exact Nat.mul_le_mul_left 2 ((Nat.le_log2 pos).1 le_rfl)

/-- Repeated square-root majorization carries the high-power logarithmic
seed bound down to the original line, conditional on the step guarantee. -/
theorem periodRankOneDescent_bound (p n J : ℕ) (hp : 0 < p)
    (degree A : ℝ) (A1 : 1 ≤ A) (s : ℕ → ℝ) (positive : ∀ j ≤ J, 0 < s j)
    (enough : n+2*p ≤ 2^J)
    (seed : log (s 0) ≤ 2 * (2 : ℝ)^J * degree + (n : ℝ) * log 2 + 2 * log p)
    (step : ∀ j < J, s (j+1) ≤ A * √(s j)) :
    log (s J) ≤ 2 * degree + 1 + 2 * log A := by
  have Ap : 0 < A := lt_of_lt_of_le zero_lt_one A1
  have A0 : 0 ≤ log A := Real.log_nonneg A1
  have inv (j : ℕ) (hj : j ≤ J) : log (s j) ≤ log (s 0) / (2 : ℝ)^j + 2*log A := by
    induction j with
    | zero => simp only [pow_zero, div_one]; linarith
    | succ j ih =>
      have small : j < J := Nat.lt_of_succ_le hj
      have sj := positive j small.le
      have next := log_le_log (positive (j+1) hj) (step j small)
      rw [log_mul Ap.ne' (Real.sqrt_pos.2 sj).ne', Real.log_sqrt sj.le] at next
      calc
        _ ≤ log A + log (s j)/2 := next
        _ ≤ log A + (log (s 0)/(2:ℝ)^j + 2*log A)/2 := by linarith [ih small.le]
        _ = _ := by rw [pow_succ]; ring
  have log2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have logp : Real.log (p : ℝ) ≤ p := by
    linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast hp : (0 : ℝ) < p)]
  have rem : (n : ℝ) * log 2 + 2*log p ≤ (2 : ℝ)^J := by
    have eq : (n : ℝ) + 2*p ≤ (2 : ℝ)^J := by exact_mod_cast enough
    have h := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  have normalized : log (s 0) / (2 : ℝ)^J ≤ 2*degree+1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^J)).2
    linarith only [seed, rem]
  exact (inv J le_rfl).trans (add_le_add normalized le_rfl)

end PrimeFiltration.RankOne
