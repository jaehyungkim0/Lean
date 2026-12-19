import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

namespace PrimeFiltration

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inverse of either trace Gram block in the prime-power period basis.
Here `c` is the weight of the all-ones matrix and `r` is the preceding
conductor. -/
theorem primePowerGramBlock_mul_inverse (r p c : ℚ)
    (hr : r ≠ 0) (hp : p ≠ 0) (hc : c * (Fintype.card ι : ℚ) = p - 1) :
    let J : Matrix ι ι ℚ := fun _ _ => 1
    (r • (p • 1 - c • J)) * ((r * p)⁻¹ • (1 + c • J)) = 1 := by
  intro J
  have JJ : J * J = (Fintype.card ι : ℚ) • J := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply]
    change ∑ _k : ι, (1 : ℚ) * 1 = (Fintype.card ι : ℚ) * 1
    simp
  have cross : (p • (1 : Matrix ι ι ℚ) - c • J) * (1 + c • J) = p • 1 := by
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_one, one_mul, mul_smul_comm, JJ,
      smul_smul, ← sub_smul, hc]
    have h : c * (p - (p - 1)) = c := by ring
    rw [h, sub_add_cancel]
  have scalar : r * (r * p)⁻¹ * p = 1 := by field_simp
  rw [smul_mul_assoc, mul_smul_comm, cross, smul_smul, smul_smul, scalar, one_smul]

/-- Each row of the inverse block has sum `1/r`.
This is the row estimate used to bound the inverse embedding coordinates. -/
theorem primePowerGramBlock_inverse_row (r p c : ℚ) (hr : 0 < r) (hp : 0 < p)
    (hc : c * (Fintype.card ι : ℚ) = p - 1) (i : ι) :
    let J : Matrix ι ι ℚ := fun _ _ => 1
    ∑ j : ι, ((r * p)⁻¹ • ((1 : Matrix ι ι ℚ) + c • J)) i j = r⁻¹ := by
  intro J
  change (∑ j : ι, (r * p)⁻¹ * ((1 : Matrix ι ι ℚ) i j + c * 1)) = r⁻¹
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have diag : ∑ j : ι, (1 : Matrix ι ι ℚ) i j = 1 := by
    simp [Matrix.one_apply]
  rw [diag]
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [mul_comm (Fintype.card ι : ℚ), hc]
  field_simp
  ring

/-- Removing the first coordinate by orthogonal projection sends a block
`c(I - J/d)` to a block `c(I - J/(d-1))`. This entry formula allows
successive elimination without computing Gram determinants. -/
theorem primePowerGram_schur_constant (c d e : ℝ) (hc : c ≠ 0)
    (hd : d ≠ 0) (hd1 : d ≠ 1) :
    c * (e - 1 / d) - (-(c / d)) ^ 2 / (c * (1 - 1 / d)) =
      c * (e - 1 / (d - 1)) := by
  have hd' : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
  have hz : 1 - 1 / d ≠ 0 := by
    have eq : 1 - 1 / d = (d - 1) / d := by field_simp
    rw [eq]
    exact div_ne_zero hd' hd
  field_simp
  ring

/-- The pivot of a normalized constant-off-diagonal block is bounded
below by half its leading scale as long as the denominator is at least two. -/
theorem primePowerGram_pivot_ge (c d : ℝ) (hc : 0 ≤ c) (hd : 2 ≤ d) :
    c / 2 ≤ c * (1 - 1 / d) := by
  have inv : 1 / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd
  have factor : 1 / 2 ≤ 1 - 1 / d := by linarith
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left factor hc

/-- Projecting the zero-residue block onto the orthogonal complement of
the vector `1` changes its denominator from `p/h` to the normalized
degree parameter `t = (p-1)/h`. -/
theorem primePowerGram_project_one (p h t e : ℝ) (ht : t ≠ 0)
    (relation : h * t = p - 1) :
    (p * e - h) / t - (-1 / t) ^ 2 = (p / t) * (e - 1 / t) := by
  field_simp
  nlinarith

end PrimeFiltration
