import PrimeFiltration.PeriodSketchProgram

namespace PrimeFiltration.OneField

variable {M : Type} [AddCommGroup M] [Module ℚ M]

/-- The projected residual and exponentially weighted covariance in the
iteration of Proposition 22.19, for a given sequence of accepted trials. -/
def projectionRecurrence (P : M →ₗ[ℚ] M) (K : M) (A : ℕ → M) : ℕ → M × M
  | 0 => (0, 0)
  | i+1 =>
    let prev := projectionRecurrence P K A i
    (P (K + (2 : ℚ) • prev.1 - A i),
      prev.2 + (1 / (2 : ℚ)^(i+1)) • A i)

/-- An idempotent projection fixes the current residual, and the residual
is determined by the weighted covariance and initial data. -/
theorem projectionRecurrence_invariant (P : M →ₗ[ℚ] M)
    (idempotent : ∀ x, P (P x) = P x) (K : M) (A : ℕ → M) (i : ℕ) :
    let state := projectionRecurrence P K A i
    P state.1 = state.1 ∧
      state.1 = ((2 : ℚ)^i - 1) • P K - ((2 : ℚ)^i) • P state.2 := by
  induction i with
  | zero => simp [projectionRecurrence]
  | succ i ih =>
    let S := projectionRecurrence P K A i
    change P S.1 = S.1 ∧ S.1 = _ at ih
    change P (P (K + (2 : ℚ) • S.1 - A i)) = P (K + (2 : ℚ) • S.1 - A i) ∧
      P (K + (2 : ℚ) • S.1 - A i) =
        ((2 : ℚ)^(i+1) - 1) • P K - ((2 : ℚ)^(i+1)) •
          P (S.2 + (1 / (2 : ℚ)^(i+1)) • A i)
    refine ⟨idempotent _, ?_⟩
    simp only [map_sub, map_add, map_smul, ih.1]
    rw [ih.2]
    simp only [smul_add, smul_sub, smul_smul]
    have cancel : ((2 : ℚ)^(i+1)) * (1 / (2 : ℚ)^(i+1)) = 1 := by field_simp
    rw [cancel, one_smul, pow_succ]
    module

/-- Each weighted covariance is a single finite sum over accepted trials.
The formula keeps its dependence on their written sizes explicit. -/
theorem projectionRecurrence_covariance (P : M →ₗ[ℚ] M) (K : M) (A : ℕ → M) (i : ℕ) :
    (projectionRecurrence P K A i).2 = ∑ j ∈ Finset.range i, (1 / (2 : ℚ)^(j+1)) • A j := by
  induction i with
  | zero => simp [projectionRecurrence]
  | succ i ih =>
    simp only [projectionRecurrence, ih, Finset.sum_range_succ]

end PrimeFiltration.OneField
