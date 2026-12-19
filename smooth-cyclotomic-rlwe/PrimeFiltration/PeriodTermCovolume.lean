import PrimeFiltration.PeriodDegreePointCost
import QL.P01.Data.Invariants

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField Real

/-- For a saturated term, the intrinsic degree lower bound implies a
determinant bound with exponents controlled by the discriminant and field degree. -/
theorem periodTerm_covol_sq_le {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {δ n m y : ℕ} {U : HermitianLattice F (Fin δ)} {Y : U.Saturated}
    (degree : finrank ℚ F = n) (disc : |(NumberField.discr F : ℝ)| ≤ 2 ^ m)
    (whole : |U.deg| ≤ y) (term : U.IsTerm Y) :
    U.metric.covol Y.1 ^ 2 ≤ 2 ^ (m*δ + 4*(n*y)) := by
  have fg := U.fg_of_le Y.2.le
  have low : -(y : ℝ) ≤ U.metric.degree Y.1 :=
    (le_min (neg_nonpos.2 (Nat.cast_nonneg _)) (abs_le.1 whole).1).trans term.min_le_deg
  have hn : 1 ≤ (n : ℝ) := by
    rw [← degree]
    exact_mod_cast finrank_pos (R := ℚ) (M := F)
  have disc_sq : intCovol F ^ 2 ≤ 2 ^ m := by
    unfold intCovol
    rw [Real.sq_sqrt (by positivity), degree]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hn)).trans disc
  have rank : moduleRank Y.1 ≤ δ := by simpa using moduleRank_le_card Y.1
  have part : (intCovol F ^ 2) ^ moduleRank Y.1 ≤ (2 : ℝ)^(m*δ) := by
    calc
      _ ≤ ((2 : ℝ)^m)^moduleRank Y.1 := pow_le_pow_left₀ (sq_nonneg _) disc_sq _
      _ ≤ ((2 : ℝ)^m)^δ := pow_le_pow_right₀ (one_le_pow₀ one_le_two) rank
      _ = _ := (pow_mul _ _ _).symm
  have exp_le : Real.exp (-((n : ℝ)*U.metric.degree Y.1)) ≤ 2 ^ (2*(n*y)) := by
    refine (Real.exp_le_exp.2 ?_).trans (exp_natCast_le_two_pow (n*y))
    rw [Nat.cast_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le.1 low) (Nat.cast_nonneg _)
  rw [U.metric.covol_eq fg, degree, mul_pow, ← pow_mul, mul_comm (moduleRank Y.1) 2, pow_mul]
  calc
    _ ≤ 2^(m*δ) * (2^(2*(n*y)))^2 :=
      mul_le_mul part (pow_le_pow_left₀ (Real.exp_pos _).le exp_le 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega

end PrimeFiltration.OneField
