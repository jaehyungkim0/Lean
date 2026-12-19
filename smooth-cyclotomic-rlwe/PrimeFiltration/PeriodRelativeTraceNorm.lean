import PrimeFiltration.PeriodRelativeTraceGram

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

variable {F L I J : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra F L] [Fintype I] [Fintype J] [IsTotallyReal L]

/-- The real norm square in restriction coordinates is the average of the
norm squares at the extending places. -/
theorem periodRelativeTraceGram_quad (β : Basis J F (I → L)) (G : Matrix I I L)
    (v : Place F) (x : I → L) :
    let c := v ∘ β.equivFun x
    c ⬝ᵥ (periodRelativeTraceGram β G).map v *ᵥ c =
      (finrank F L : ℝ)⁻¹ * ∑ w ∈ v.above L, (w ∘ x) ⬝ᵥ G.map w *ᵥ (w ∘ x) := by
  intro c
  rw [periodRelativeTraceGram_map, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
    dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  have hx : upAt β w *ᵥ c = w ∘ x := by
    simpa only [LinearEquiv.symm_apply_apply] using periodRelativeTraceGram_up β v hw (β.equivFun x)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hx]

/-- Dividing the relative trace by the relative degree preserves the
normalized mean of the norm square over all real embeddings. -/
theorem periodRelativeTraceGram_mean (β : Basis J F (I → L)) (G : Matrix I I L) (x : I → L) :
    mean (fun v : Place F => (v ∘ β.equivFun x) ⬝ᵥ
      (periodRelativeTraceGram β G).map v *ᵥ (v ∘ β.equivFun x)) =
      mean (fun w : Place L => (w ∘ x) ⬝ᵥ G.map w *ᵥ (w ∘ x)) := by
  classical
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  have nF : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have d : (finrank F L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  simp_rw [periodRelativeTraceGram_quad]
  unfold mean
  rw [← Finset.mul_sum, Place.sum_sum_above, ← finrank_mul_finrank ℚ F L, Nat.cast_mul]
  field_simp

end PrimeFiltration.OneField
