import PrimeFiltration.PeriodRelativeLiftForm
import QL.LinAlg.Positive.Order

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField
open scoped MatrixOrder Classical

variable {F L I J κ : Type} [Field F] [Field L] [NumberField F] [NumberField L]
    [IsTotallyReal L] [Algebra F L] [Fintype I] [Fintype J] [Fintype κ]
    [DecidableEq I] [DecidableEq κ]

/-- Contracting the averaged trace metric with the selected block keeps
exactly one summand. The scalar is p squared divided by the relative degree. -/
theorem periodRelativeLiftReal_trace (β : Basis J F (I → L)) (b : Basis κ ℚ L)
    (p : ℕ) (G : Matrix I I L) (v : Place L) :
    let R := periodRelativeLiftReal β b p v
    Rᵀ * (periodRelativeTraceGram β G).map (v.below F) * R =
      ((p : ℝ)^2 / (finrank F L : ℝ)) • G.map v := by
  classical
  intro R
  rw [periodRelativeTraceGram_map, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  have expand (w : Place L) :
      Rᵀ * ((upAt β w)ᵀ * G.map w * upAt β w) * R =
        (upAt β w * R)ᵀ * G.map w * (upAt β w * R) := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  simp only [expand]
  have member : v ∈ (v.below F).above L := Place.mem_above.2 rfl
  rw [Finset.sum_eq_single_of_mem v member (fun w hw hne => by
    rw [periodRelativeLiftReal_blocks β b p v w hw]
    simp [Ne.symm hne])]
  rw [periodRelativeLiftReal_blocks β b p v v member, ite_eq_left rfl]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul]
  congr 1
  ring

/-- The child form comparison transfers to the precisely selected block. -/
theorem periodRelativeLiftForm_order (β : Basis J F (I → L)) (b : Basis κ ℚ L)
    (p : ℕ) (G : Matrix I I L) (H : Matrix J J F) (v : Place L) {c₁ c₂ : ℝ}
    (lo : c₁ • (periodRelativeTraceGram β G).map (v.below F) ≤ H.map (v.below F))
    (hi : H.map (v.below F) ≤ c₂ • (periodRelativeTraceGram β G).map (v.below F)) :
    (c₁ * ((p : ℝ)^2 / (finrank F L : ℝ))) • G.map v ≤ (periodRelativeLiftForm β b p H).map v ∧
    (periodRelativeLiftForm β b p H).map v ≤ (c₂ * ((p : ℝ)^2 / (finrank F L : ℝ))) • G.map v := by
  let R := periodRelativeLiftReal β b p v
  rw [periodRelativeLiftForm_map]
  have transfer (c : ℝ) :
      Rᵀ * (c • (periodRelativeTraceGram β G).map (v.below F)) * R =
        (c * ((p : ℝ)^2 / (finrank F L : ℝ))) • G.map v := by
    rw [Matrix.mul_smul, Matrix.smul_mul, periodRelativeLiftReal_trace, smul_smul]
  constructor
  · simpa only [Matrix.transpose_transpose, transfer] using Matrix.conj_mono lo Rᵀ
  · simpa only [Matrix.transpose_transpose, transfer] using Matrix.conj_mono hi Rᵀ

end PrimeFiltration.OneField
