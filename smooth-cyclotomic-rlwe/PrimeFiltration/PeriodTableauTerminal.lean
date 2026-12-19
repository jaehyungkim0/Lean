import PrimeFiltration.PeriodTableauTrace

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix Module NumberField
open scoped MatrixOrder

variable {E I J W α : Type} {κ : α → Type} [Field E] [NumberField E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W]
    [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (κ a)]

/-- The high shapes are the final segment at the projection cutoff. -/
noncomputable def tableauHighIndices (C : Calculus E I J W α κ) : Finset α :=
  Finset.univ.filter fun a => eStar C.t ≤ C.size a

/-- The correction to round after the covariance iterations. -/
def tableauTerminalTarget (C : Calculus E I J W α κ) (lam₀ : ℚ)
    (F Ψ K₁ H : Matrix I I E) : Matrix I I E :=
  H + C.proj (K₁ - H) + (3*lam₀ : ℚ) • C.L.T - Ψ - F

set_option maxHeartbeats 1700000 in
/-- Exact high-shape rounding of the terminal target produces the required
integral correction and trace majorant over an arbitrary totally real
field. The caller supplies the certified rounded functionals. -/
theorem tableauTerminalRound_spec [IsTotallyReal E]
    (C : Calculus E I J W α κ) (valid : C.Valid)
    {s i : ℕ} {b lam₀ S : ℚ} {K₁ : Matrix I I E} {A : ℕ → Matrix I I E}
    (inv : TableauSumInv C s b K₁ A i) (hb : 0 ≤ b) (hlam : 0 < lam₀) (hS : 0 < S) (hm : 0 < i*s)
    (v₀ : Place E) (symm : K₁.IsSymm) (F Ψ : Matrix I I E) (integral : C.L.HasIntegralValues F)
    (inHigh : K₁ + (3*lam₀ : ℚ) • C.L.T - Ψ - F ∈ C.high)
    {d : ℝ} (init : ∀ v : Place E, NormLe (C.L.T.map v) ((C.proj K₁).map v) d)
    (small : ((2:ℝ)^i)⁻¹ * (d + (b:ℝ)/2^5) ≤ lam₀)
    (budget : 2 * ((i*s : ℕ) : ℝ) * ((s : ℝ)*b) + (2 * Fintype.card I : ℝ) * (5*lam₀) ≤ S)
    {ρ : α → ℚ} {χ : ∀ a, κ a → E}
    (roundCap : (2 * ∑ a ∈ tableauHighIndices C, (ρ a : ℝ)) ≤ lam₀)
    (passed : C.fil.Passed C.L.T (tableauHighIndices C) ρ
      (tableauTerminalTarget C lam₀ F Ψ K₁ (tableauSum C K₁ A i).2) χ) :
    let H := (tableauSum C K₁ A i).2
    let F' := F + C.fil.rounded (tableauHighIndices C) χ
    let K := F' + Ψ
    C.L.HasIntegralValues F' ∧ F' - F ∈ C.high ∧
      TotLe ((lam₀ : E) • C.L.T) K ∧
      C.L.TraceCond (fun v => K.map v) (tableauTraceMajorant (i*s) H K) S := by
  let H := (tableauSum C K₁ A i).2
  let X := tableauTerminalTarget C lam₀ F Ψ K₁ H
  let rounded := C.fil.rounded (tableauHighIndices C) χ
  let F' := F + rounded
  let K := F' + Ψ
  have high : X ∈ C.high := tableauSum_target_sub_mem C valid inv v₀ symm inHigh
  have filterEq : ↑(tableauHighIndices C) = {a | eStar C.t ≤ C.size a} \ (∅ : Set α) := by
    ext a
    simp [tableauHighIndices]
  obtain ⟨val, mem, errMem, errEq, errBound⟩ := valid.filtered.orders_upper C.L.over
    (valid.isUpperSet _) filterEq high passed
  rw [valid.filtered.on_empty, Submodule.mem_bot, sub_eq_zero] at errEq
  rw [← errEq] at errMem errBound
  have errSymm : (rounded - X).IsSymm := valid.mem_space.1 (C.ord_le_space _ errMem)
  have between (v : Place E) :
      (lam₀ : ℝ) • C.L.T.map v ≤ K.map v - H.map v ∧
      K.map v - H.map v ≤ (5*(lam₀ : ℝ)) • C.L.T.map v := by
    have residual := (tableauSum_proj_residual_bound C valid inv v (init v)).mono small
    have err := (C.L.over v ▸ errBound v).mono roundCap
    obtain ⟨loResidual, hiResidual⟩ := (normLe_iff (C.L.totPos v)
      ((valid.mem_space.1 (valid.proj_mem _)).map v)).1 residual
    obtain ⟨loErr, hiErr⟩ := (normLe_iff (C.L.totPos v) (errSymm.map v)).1 err
    have bridge : K.map v - H.map v =
        (C.proj (K₁ - H)).map v + (3*(lam₀ : ℝ)) • C.L.T.map v + (rounded - X).map v := by
      ext a c
      simp [K, F', X, tableauTerminalTarget, Rat.smul_def, map_ofNat]
      ring
    rw [bridge]
    constructor
    · linear_combination (norm := (apply le_of_eq; module)) hiResidual + hiErr
    · linear_combination (norm := (apply le_of_eq; module)) loResidual + loErr
  have restPos (v : Place E) : (K.map v - H.map v).PosDef :=
    ((C.L.totPos v).smul (Rat.cast_pos.2 hlam)).of_le (between v).1
  have lo : TotLe ((lam₀ : E) • C.L.T) K := smul_totLe_iff.2 fun v => by
    have positive : 0 ≤ H.map v := by
      simpa only [H, Matrix.map_zero _ (map_zero v)] using (inv.covariance_nonneg v)
    exact (between v).1.trans (sub_le_self _ positive)
  refine ⟨?_, ?_, lo, tableauTraceMajorant_spec C valid inv hb hm K hS restPos (fun v => (between v).2) budget⟩
  · intro a ha c hc
    rw [add_mulVec, dotProduct_add]
    exact (integral a ha c hc).add (val a ha c hc)
  · change F + rounded - F ∈ C.high
    rwa [add_sub_cancel_left]

end PrimeFiltration.OneField
