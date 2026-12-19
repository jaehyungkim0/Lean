import PrimeFiltration.PeriodLatticeRoundingTest
import QL.LinAlg.Form.Schwarz

namespace PrimeFiltration.OneField
open QL Matrix Module NumberField

/-- Accepted rational PSD tests bound each entry of the tested matrix
by the fixed comparison trace. -/
theorem abs_entry_le_trace_of_period_tests {ι : Type} [Fintype ι]
    (B A : Matrix ι ι ℚ) (lo : (A-B).PosSemidef) (hi : (A+B).PosSemidef) (i j : ι) :
    |B i j| ≤ 2*A.trace := by
  have sumTrace : ((A-B)+(A+B)).trace = 2*A.trace := by
    simp only [trace_add, trace_sub]
    ring
  have plusDiag (i : ι) : (A+B) i i ≤ 2*A.trace := by
    have h := Finset.single_le_sum (f := fun j => ((A-B)+(A+B)) j j)
      (fun j _ => add_nonneg (lo.diag_nonneg (i := j)) (hi.diag_nonneg (i := j)))
      (Finset.mem_univ i)
    change (A-B) i i + (A+B) i i ≤ ((A-B)+(A+B)).trace at h
    rw [sumTrace] at h
    linarith [lo.diag_nonneg (i := i)]
  have minusDiag (i : ι) : (A-B) i i ≤ 2*A.trace := by
    have h := Finset.single_le_sum (f := fun j => ((A-B)+(A+B)) j j)
      (fun j _ => add_nonneg (lo.diag_nonneg (i := j)) (hi.diag_nonneg (i := j)))
      (Finset.mem_univ i)
    change (A-B) i i + (A+B) i i ≤ ((A-B)+(A+B)).trace at h
    rw [sumTrace] at h
    linarith [hi.diag_nonneg (i := i)]
  have hp := hi.abs_apply_le plusDiag i j
  have hm := lo.abs_apply_le minusDiag i j
  simp only [Matrix.add_apply, Matrix.sub_apply] at hp hm
  -- Applying the bounds to the difference of the two PSD matrices.
  exact (abs_le.2 ⟨by linarith [(abs_le.1 hp).1, (abs_le.1 hm).2],
    by linarith [(abs_le.1 hp).2, (abs_le.1 hm).1]⟩ : |B i j| ≤ 2*A.trace)

end PrimeFiltration.OneField
