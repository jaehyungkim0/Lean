import PrimeFiltration.PeriodTableauSum

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix Module NumberField
open scoped MatrixOrder

variable {E I J W α : Type} {κ : α → Type} [Field E] [NumberField E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W]
    [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (κ a)]
    (C : Calculus E I J W α κ)

theorem tableauSum_proj_residual [IsTotallyReal E] (valid : C.Valid)
    (K : Matrix I I E) (A : ℕ → Matrix I I E) (i : ℕ) :
    C.proj (K - (tableauSum C K A i).2) =
      ((2:ℚ)^i)⁻¹ • (C.proj K + (tableauSum C K A i).1) := by
  have idempotent (X : Matrix I I E) :
      (C.proj.restrictScalars ℚ) ((C.proj.restrictScalars ℚ) X) = (C.proj.restrictScalars ℚ) X :=
    valid.proj_proj X
  have closed := (projectionRecurrence_invariant (C.proj.restrictScalars ℚ) idempotent K A i).2
  change (tableauSum C K A i).1 = _ at closed
  rw [map_sub, closed]
  simp only [LinearMap.restrictScalars_apply]
  change C.proj K - C.proj (tableauSum C K A i).2 = _
  have combined : C.proj K + ((2:ℚ)^i - 1) • C.proj K = (2:ℚ)^i • C.proj K := by module
  rw [← add_sub_assoc, combined, ← smul_sub, smul_smul]
  rw [inv_mul_cancel₀ (by positivity), one_smul]

/-- Shrink the terminal projected remainder by the proved dyadic factor. -/
theorem tableauSum_proj_residual_bound [IsTotallyReal E] (valid : C.Valid)
    {s i : ℕ} {b : ℚ} {K : Matrix I I E} {A : ℕ → Matrix I I E}
    (inv : TableauSumInv C s b K A i) (v : Place E) {d : ℝ}
    (init : NormLe (C.L.T.map v) ((C.proj K).map v) d) :
    NormLe (C.L.T.map v) ((C.proj (K - (tableauSum C K A i).2)).map v)
      (((2:ℝ)^i)⁻¹ * (d+(b:ℝ)/2^5)) := by
  have mapped : (C.proj (K - (tableauSum C K A i).2)).map v =
      ((2:ℝ)^i)⁻¹ • ((C.proj K).map v + (tableauSum C K A i).1.map v) := by
    rw [tableauSum_proj_residual C valid]
    ext a c
    simp [Rat.smul_def, map_ofNat, mul_add]
  rw [mapped]
  simpa only [abs_of_nonneg (show 0 ≤ ((2:ℝ)^i)⁻¹ by positivity)] using
    (init.add (inv.residual_le v)).smul (((2:ℝ)^i)⁻¹)

/-- The terminal correction lies in the high part of the intrinsic
filtration whenever the initial discrepancy is already in that part. -/
theorem tableauSum_target_sub_mem [IsTotallyReal E] (valid : C.Valid)
    {s i : ℕ} {b : ℚ} {K D F Ψ : Matrix I I E} {A : ℕ → Matrix I I E}
    (inv : TableauSumInv C s b K A i) (v₀ : Place E) (symm : K.IsSymm)
    (inHigh : K + D - Ψ - F ∈ C.high) :
    (tableauSum C K A i).2 + C.proj (K - (tableauSum C K A i).2) + D - Ψ - F ∈ C.high := by
  let H := (tableauSum C K A i).2
  have correction : H + C.proj (K - H) - K ∈ C.high := by
    have hsymm := symm.sub (inv.covariance_nonneg.isSymm_of_nonneg v₀)
    convert neg_mem (valid.sub_proj_mem (valid.mem_space.2 hsymm)) using 1
    abel
  change H + C.proj (K - H) + D - Ψ - F ∈ C.high
  convert add_mem correction inHigh using 1
  abel

end PrimeFiltration.OneField
