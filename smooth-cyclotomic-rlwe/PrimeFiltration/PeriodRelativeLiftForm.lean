import PrimeFiltration.PeriodRelativeLiftBlocks
import QL.P01.Tower.Restriction

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField
open scoped Classical

variable {F L I J κ : Type} [Field F] [Field L] [NumberField L]
    [Algebra F L] [Fintype I] [Fintype J] [Fintype κ] [DecidableEq κ]

/-- Absolute trace-dual lift, evaluated on two upper-field vectors. -/
noncomputable def periodRelativeLiftValue
    (β : Basis J F (I → L)) (b : Basis κ ℚ L) (p : ℕ) (H : Matrix J J F) (x y : I → L) : L :=
  ∑ i, ∑ j, b i * b j * algebraMap F L
    (β.equivFun (((p : L) * b.traceDual i) • x) ⬝ᵥ H *ᵥ
      β.equivFun (((p : L) * b.traceDual j) • y))

omit [Fintype I] in
theorem periodRelativeLiftValue_map (β : Basis J F (I → L)) (b : Basis κ ℚ L)
    (p : ℕ) (H : Matrix J J F) (v : Place L) (x y : I → L) :
    v (periodRelativeLiftValue β b p H x y) =
      periodRelativeLiftVector β b p v x ⬝ᵥ H.map (v.below F) *ᵥ periodRelativeLiftVector β b p v y := by
  unfold periodRelativeLiftValue periodRelativeLiftVector
  simp only [map_sum,map_mul,sum_dotProduct,mulVec_sum,dotProduct_sum,smul_dotProduct,
    mulVec_smul,dotProduct_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have form (a c : J → F) :
      (v.below F) (a ⬝ᵥ H *ᵥ c) =
        ((v.below F) ∘ a) ⬝ᵥ H.map (v.below F) *ᵥ ((v.below F) ∘ c) := by
    simp only [dotProduct,mulVec,map_sum,map_mul,Matrix.map_apply,Function.comp_apply]
  change v (b i) * v (b j) * (v.below F)
    (β.equivFun (((p : L) * b.traceDual i) • x) ⬝ᵥ H *ᵥ
      β.equivFun (((p : L) * b.traceDual j) • y)) = _
  rw [form]
  ring

variable [DecidableEq I]

/-- The lift in the standard coordinates of the upper-field module. -/
noncomputable def periodRelativeLiftForm
    (β : Basis J F (I → L)) (b : Basis κ ℚ L) (p : ℕ) (H : Matrix J J F) : Matrix I I L :=
  of fun i j => periodRelativeLiftValue β b p H (Pi.single i 1) (Pi.single j 1)

/-- The real coordinate map whose columns lift the upper-field coordinate
vectors into the lower-field coordinates at the chosen place. -/
noncomputable def periodRelativeLiftReal (β : Basis J F (I → L)) (b : Basis κ ℚ L)
    (p : ℕ) (v : Place L) : Matrix J I ℝ :=
  of fun j i => periodRelativeLiftVector β b p v (Pi.single i 1) j

omit [Fintype I] in
theorem periodRelativeLiftForm_map (β : Basis J F (I → L)) (b : Basis κ ℚ L)
    (p : ℕ) (H : Matrix J J F) (v : Place L) :
    (periodRelativeLiftForm β b p H).map v =
      (periodRelativeLiftReal β b p v)ᵀ * H.map (v.below F) * periodRelativeLiftReal β b p v := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [periodRelativeLiftForm, periodRelativeLiftReal, Matrix.map_apply, Matrix.of_apply,
    Matrix.transpose_apply, periodRelativeLiftValue_map, dotProduct, mulVec, Matrix.mul_apply]

theorem periodRelativeLiftReal_blocks (β : Basis J F (I → L)) (b : Basis κ ℚ L)
    (p : ℕ) (v w : Place L) (above : w ∈ (v.below F).above L) :
    upAt β w * periodRelativeLiftReal β b p v =
      if v = w then (p : ℝ) • (1 : Matrix I I ℝ) else 0 := by
  apply Matrix.ext
  intro i j
  have e := congrFun (periodRelativeLiftVector_blocks β b p v w above (Pi.single j 1)) i
  change (upAt β w * periodRelativeLiftReal β b p v) i j = _
  have left : (upAt β w * periodRelativeLiftReal β b p v) i j =
      (upAt β w *ᵥ periodRelativeLiftVector β b p v (Pi.single j 1)) i := rfl
  rw [left,e]
  by_cases hj : i = j <;> by_cases h : v = w <;>
    simp [h,hj,Pi.smul_apply,Function.comp_apply,one_apply]

end PrimeFiltration.OneField
