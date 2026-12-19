import QL.LinAlg.Gram.Block

namespace PrimeFiltration
open Matrix

variable {E ι κ : Type} [Field E] [Fintype κ] [DecidableEq κ]

/-- The residual after eliminating the principal rows and columns selected by
`P`, expressed using the original matrix. -/
noncomputable def selectedSchur (B : Matrix ι ι E) (P : κ → ι) : Matrix ι ι E :=
  B - B.submatrix id P * (B.submatrix P P)⁻¹ * B.submatrix P id

private theorem selectedSchur_entry (B : Matrix ι ι E) (P : κ → ι) (i j : ι) :
    selectedSchur B P i j = B i j -
      ((fun k => B i (P k)) ⬝ᵥ ((B.submatrix P P)⁻¹ *ᵥ fun k => B (P k) j)) := by
  change B i j - (B.submatrix id P * (B.submatrix P P)⁻¹ * B.submatrix P id).col j i = _
  rw [Matrix.col_mul_eq_mulVec_col, ← mulVec_mulVec]
  rfl

private noncomputable def borderedSolution (U : Matrix κ κ E) (col row : κ → E) (a : E)
    (b : κ ⊕ Unit → E) : κ ⊕ Unit → E :=
  let x := U⁻¹ *ᵥ (b ∘ Sum.inl)
  let t := (a - row ⬝ᵥ (U⁻¹ *ᵥ col))⁻¹ * (b (.inr ()) - row ⬝ᵥ x)
  Sum.elim (x - t • (U⁻¹ *ᵥ col)) (fun _ => t)

private theorem borderedSolution_correct (U : Matrix κ κ E) (col row : κ → E) (a : E)
    (hU : IsUnit U.det) (ha : a - row ⬝ᵥ (U⁻¹ *ᵥ col) ≠ 0) (b : κ ⊕ Unit → E) :
    fromBlocks U (of fun i (_ : Unit) => col i) (of fun (_ : Unit) j => row j) (of fun _ _ => a)
      *ᵥ borderedSolution U col row a b = b := by
  let x := U⁻¹ *ᵥ (b ∘ Sum.inl)
  let t := (a - row ⬝ᵥ (U⁻¹ *ᵥ col))⁻¹ * (b (.inr ()) - row ⬝ᵥ x)
  have hx : U *ᵥ x = b ∘ Sum.inl := by rw [show x = U⁻¹ *ᵥ (b ∘ Sum.inl) from rfl,
    mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  have hc : U *ᵥ (U⁻¹ *ᵥ col) = col := by rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  funext i
  cases i with
  | inl i =>
    change (∑ s, _ * borderedSolution U col row a b s) = b (.inl i)
    rw [Fintype.sum_sum_type]
    change (U *ᵥ (x - t • (U⁻¹ *ᵥ col))) i + (∑ _ : Unit, col i * t) = _
    rw [mulVec_sub, mulVec_smul, hc, hx]
    simp [mul_comm]
  | inr i =>
    cases i
    change (∑ s, _ * borderedSolution U col row a b s) = b (.inr ())
    rw [Fintype.sum_sum_type]
    change row ⬝ᵥ (x - t • (U⁻¹ *ᵥ col)) + (∑ _ : Unit, a * t) = _
    rw [dotProduct_sub, dotProduct_smul]
    simp only [Fintype.sum_unique, smul_eq_mul]
    have key : (a - row ⬝ᵥ (U⁻¹ *ᵥ col)) * t = b (.inr ()) - row ⬝ᵥ x := by
      dsimp only [t]
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    linear_combination key

/-- Appending a nonzero Schur pivot preserves invertibility of the selected
principal block, and the new exact Schur expression is the same rank-one update. -/
theorem selectedSchur_append (B : Matrix ι ι E) (P : κ → ι) (i : ι)
    (hP : IsUnit (B.submatrix P P).det) (hi : selectedSchur B P i i ≠ 0) :
    let P' := Sum.elim P (fun _ : Unit => i)
    let S := selectedSchur B P
    IsUnit (B.submatrix P' P').det ∧
      selectedSchur B P' = S - (S i i)⁻¹ • vecMulVec (S.col i) (S.row i) := by
  let P' := Sum.elim P (fun _ : Unit => i)
  let U := B.submatrix P P
  let col := fun j : κ => B (P j) i
  let row := fun j : κ => B i (P j)
  let S := selectedSchur B P
  have block : B.submatrix P' P' =
      fromBlocks U (of fun j (_ : Unit) => col j) (of fun (_ : Unit) j => row j) (of fun _ _ => B i i) := by
    apply Matrix.ext
    intro j k
    cases j <;> cases k <;> rfl
  have nonzero : B i i - row ⬝ᵥ (U⁻¹ *ᵥ col) ≠ 0 := by
    rw [← selectedSchur_entry B P i i]
    exact hi
  have solved (b : κ ⊕ Unit → E) :
      B.submatrix P' P' *ᵥ borderedSolution U col row (B i i) b = b := by
    rw [block]
    exact borderedSolution_correct _ _ _ _ hP nonzero _
  have unit : IsUnit (B.submatrix P' P').det :=
    (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1
      (fun b => ⟨borderedSolution U col row (B i i) b, solved b⟩))
  refine ⟨unit, Matrix.ext fun u j => ?_⟩
  let b : κ ⊕ Unit → E := fun z => B (P' z) j
  let x := U⁻¹ *ᵥ (b ∘ Sum.inl)
  let t := (S i i)⁻¹ * S i j
  have tEq : (B i i - row ⬝ᵥ (U⁻¹ *ᵥ col))⁻¹ * (b (.inr ()) - row ⬝ᵥ x) = t := by
    change _ = (selectedSchur B P i i)⁻¹ * selectedSchur B P i j
    rw [selectedSchur_entry B P i i, selectedSchur_entry B P i j]
    rfl
  have inv : (B.submatrix P' P')⁻¹ *ᵥ b = borderedSolution U col row (B i i) b := by
    apply mulVec_injective_of_det_ne_zero unit.ne_zero
    rw [mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec, solved]
  rw [selectedSchur_entry B P' u j]
  change B u j - ((fun z => B u (P' z)) ⬝ᵥ ((B.submatrix P' P')⁻¹ *ᵥ b)) =
    (S - (S i i)⁻¹ • vecMulVec (S.col i) (S.row i)) u j
  have solForm : borderedSolution U col row (B i i) b =
      Sum.elim (x - t • (U⁻¹ *ᵥ col)) (fun _ : Unit => t) := by
    change Sum.elim
      (x - ((B i i - row ⬝ᵥ (U⁻¹ *ᵥ col))⁻¹ * (b (.inr ()) - row ⬝ᵥ x)) • (U⁻¹ *ᵥ col))
      (fun _ : Unit => (B i i - row ⬝ᵥ (U⁻¹ *ᵥ col))⁻¹ * (b (.inr ()) - row ⬝ᵥ x)) = _
    rw [tEq]
  rw [inv, solForm, dotProduct, Fintype.sum_sum_type]
  change B u j - ((fun z : κ => B u (P z)) ⬝ᵥ (x - t • (U⁻¹ *ᵥ col)) +
      (∑ _ : Unit, B u i * t)) = _
  simp only [dotProduct_sub, dotProduct_smul, Fintype.sum_unique, Matrix.sub_apply, Matrix.smul_apply,
    vecMulVec_apply, Matrix.col_apply, Matrix.row_apply, smul_eq_mul]
  change _ = selectedSchur B P u j - (S i i)⁻¹ * (selectedSchur B P u i * S i j)
  rw [selectedSchur_entry B P u j, selectedSchur_entry B P u i]
  dsimp only [t, x, P', b, col, U, Function.comp_def, Sum.elim_inl]
  ring

end PrimeFiltration
