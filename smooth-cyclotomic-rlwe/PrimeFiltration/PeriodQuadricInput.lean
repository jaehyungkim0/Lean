import PrimeFiltration.PeriodTableauLowRankSpec
import QL.P01.DescentSetup.Calculus

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix NumberField
open scoped MatrixOrder

variable {E ι ι' υ α : Type} {τ : α → Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Fintype ι] [Fintype ι'] [Fintype υ] [Fintype α] [LinearOrder α] [OrderBot α]
  [DecidableEq ι] [DecidableEq ι'] [∀ a, Fintype (τ a)] [∀ a, DecidableEq (τ a)]
  {C : Calculus E ι ι' υ α τ}

def periodQuadricPsi (I : ℚ) (χ : ι → E) : ι → E :=
  ((1 / I : ℚ) : E) • χ

noncomputable def periodQuadricLowSet (C : Calculus E ι ι' υ α τ) : Finset α :=
  Finset.univ.filter fun a => a ≠ ⊥ ∧ C.size a < eStar C.t

noncomputable def periodQuadricVanishing (C : Calculus E ι ι' υ α τ) (I lam : ℚ)
    (χ : ι → E) : Matrix ι ι E :=
  (lam : E) • (C.Q (periodQuadricPsi I χ) - sqf (periodQuadricPsi I χ))

omit [IsTotallyReal E] [Fintype υ] [Fintype α] [LinearOrder α] [OrderBot α]
  [DecidableEq ι] [DecidableEq ι'] [∀ a, DecidableEq (τ a)] in
theorem periodQuadricPsi_absLe {I : ℚ} {χ : ι → E} (hI : 0 < I)
    (rounded : C.L.Rounded C.lift₀ C.L'.T (I/4) ((I : E) • C.psi₀) χ) :
    AbsLe (C.lift₀ (periodQuadricPsi I χ - C.psi₀)) (((1 / 4 : ℚ) : E) • C.L'.T) := by
  have eq : C.lift₀ (periodQuadricPsi I χ - C.psi₀) =
      ((1 / I : ℚ) : E) • C.lift₀ (χ - (I : E) • C.psi₀) := by
    rw [← map_smul, smul_sub, smul_smul, ← Rat.cast_mul, one_div_mul_cancel hI.ne',
      Rat.cast_one, one_smul, periodQuadricPsi]
  have h := rounded.le.smul (a := 1 / I) (by positivity)
  rwa [← eq, smul_smul, ← Rat.cast_mul, show 1/I*(I/4) = 1/4 by field_simp] at h

omit [IsTotallyReal E] [∀ a, DecidableEq (τ a)] in
theorem periodQuadricLowSet_eq (valid : C.Valid) :
    (periodQuadricLowSet C : Set α) = {a | 2 ≤ C.size a} \ {a | eStar C.t ≤ C.size a} := by
  ext a
  simp [periodQuadricLowSet, ← valid.size_lt_two]
  omega

omit [∀ a, DecidableEq (τ a)] in
theorem periodQuadricVanishing_mem (valid : C.Valid) {I lam : ℚ} {χ : ι → E} (hI : 0 < I)
    (rounded : C.L.Rounded C.lift₀ C.L'.T (I/4) ((I : E) • C.psi₀) χ) :
    periodQuadricVanishing C I lam χ ∈ C.ord 2 := by
  classical
  exact Submodule.smul_mem _ _ (valid.reference (periodQuadricPsi_absLe hI rounded)).2.2.1

omit [∀ a, DecidableEq (τ a)] in
set_option maxHeartbeats 1000000 in
/-- The rounded low-order correction gives the actual integral form and
two-sided starting covariance bound used by the high-order program. -/
theorem periodQuadricLowInput_correct (valid : C.Valid) {I lam : ℚ} {χ : ι → E}
    {ρ : α → ℚ} {η : ∀ a, τ a → E}
    (hI : 0 < I) (hLam : 0 < lam)
    (rounded : C.L.Rounded C.lift₀ C.L'.T (I/4) ((I : E) • C.psi₀) χ)
    (passed : C.fil.Passed C.L.T (periodQuadricLowSet C) ρ (periodQuadricVanishing C I lam χ) η)
    (cap : 2 * ∑ a ∈ periodQuadricLowSet C, (ρ a : ℝ) ≤ (lam : ℝ)/16) :
    let B := periodQuadricLowSet C
    let V := periodQuadricVanishing C I lam χ
    let ψ := periodQuadricPsi I χ
    let F := C.fil.rounded B η
    let Ψ := (lam : E) • sqf ψ
    let X := C.fil.error B V η
    let K := (lam : E) • C.Q ψ + X
    C.L.HasIntegralValues F ∧ F ∈ C.ord 2 ∧ K.IsSymm ∧ K - Ψ - F ∈ C.high ∧
    ∀ v : Place E, ((lam : ℝ)/2) • C.L.T.map v ≤ K.map v ∧ K.map v ≤ (2*(lam : ℝ)) • C.L.T.map v := by
  classical
  intro B V ψ F Ψ X K
  obtain ⟨Fint, Ford, Xord, hmem, error⟩ := valid.filtered.orders_upper C.L.over
    (valid.isUpperSet 2) (periodQuadricLowSet_eq valid) (periodQuadricVanishing_mem valid hI rounded) passed
  obtain ⟨lo, hi, qmem, _⟩ := valid.reference (periodQuadricPsi_absLe hI rounded)
  have hsymm {A : Matrix ι ι E} (hA : A ∈ C.ord 2) : A.IsSymm :=
    valid.mem_space.1 (Calculus.ord_le_space 2 hA)
  have qsymm : (C.Q ψ).IsSymm := by
    have qmem' : C.Q ψ - sqf ψ ∈ C.ord 2 := qmem
    have hs := (hsymm qmem').add (isSymm_sqf ψ)
    rwa [sub_add_cancel] at hs
  have relation : K - Ψ - F = -(F - V - X) := by
    dsimp only [K, Ψ, V, periodQuadricVanishing, ψ]
    rw [smul_sub]
    abel
  refine ⟨Fint, Ford, (qsymm.smul _).add (hsymm Xord), relation ▸ ?_, ?_⟩
  · exact neg_mem hmem
  · intro v
    obtain ⟨X_le, neg_X_le⟩ := (normLe_iff (C.L.totPos v) ((hsymm Xord).map v)).1 <|
      (C.L.over v ▸ error v).mono cap
    have lam_nonneg : (0 : ℝ) ≤ (lam : ℝ) := Rat.cast_nonneg.2 hLam.le
    have le_Q := smul_le_smul_of_nonneg_left (smul_totLe_iff.1 lo v) lam_nonneg
    have Q_le := smul_le_smul_of_nonneg_left (totLe_smul_iff.1 hi v) lam_nonneg
    change _ ≤ (((lam : E) • C.Q ψ + X).map v) ∧
      (((lam : E) • C.Q ψ + X).map v) ≤ _
    rw [Matrix.map_add _ (map_add v), QL.map_ratCast_smul]
    constructor
    · linear_combination (norm := (apply le_of_eq; push_cast; module)) le_Q + neg_X_le
    · have extra : 0 ≤ ((3/8 : ℝ) * (lam : ℝ)) • C.L.T.map v :=
        smul_nonneg (by positivity) (C.L.totPos v).posSemidef.nonneg
      linear_combination (norm := (apply le_of_eq; push_cast; module)) Q_le + X_le + extra


omit [IsTotallyReal E] [Fintype υ] [Fintype α] [LinearOrder α] [OrderBot α]
  [DecidableEq ι] [DecidableEq ι'] [∀ a, DecidableEq (τ a)] in
/-- The low-rank correction preserves the prescribed low components and
its lower metric bound implies positivity at every place. -/
theorem periodQuadricHighOutput {F F' Ψ K : Matrix ι ι E} {s : ℚ} (hs : 0 < s)
    (inHigh : K - Ψ - F ∈ C.high) (changeHigh : F' - F ∈ C.high)
    (lower : TotLe ((s : E) • C.L.T) (F' + Ψ)) :
    TotPos (F' + Ψ) ∧ F' + Ψ - K ∈ C.high := by
  refine ⟨lower.totPos ?_, ?_⟩
  · intro v
    rw [QL.map_ratCast_smul]
    exact (C.L.totPos v).smul (Rat.cast_pos.2 hs)
  · convert sub_mem changeHigh inHigh using 1
    abel

omit [IsTotallyReal E] [∀ a, DecidableEq (τ a)] in
theorem periodQuadricFlagVanishing (valid : C.Valid)
    {F F' : Matrix ι ι E} (base : F ∈ C.ord 2) (changeHigh : F' - F ∈ C.high) :
    F' ∈ C.ord 2 ∧ ∀ y, C.IsFlag y → y ⬝ᵥ F' *ᵥ y = 0 := by
  have ord : F' ∈ C.ord 2 := by
    have eq := add_mem (Calculus.high_le_ord_two changeHigh) base
    simpa only [sub_add_cancel] using eq
  exact ⟨ord, (valid.mem_ord_two _ (Calculus.ord_le_space 2 ord)).1 ord⟩

end PrimeFiltration.OneField
