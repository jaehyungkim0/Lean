import PrimeFiltration.PeriodTableauRoundParameters
import PrimeFiltration.PeriodTableauTerminalData

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix NumberField Module
open scoped MatrixOrder

variable {F I : Type} [Field F] [NumberField F] [Fintype I] {n r : ℕ}

/-- The actual written shifted form passed to the low-rank covariance loop. -/
def writtenTableauShiftedForm (lam : ℚ) (H K : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  K - (3 * tableauShift lam r : ℚ) • H

omit [Fintype I] in
theorem writtenTableauShiftedForm_eq (θ : Basis (Fin n) ℚ F) (e : Fin r ≃ I)
    (lam : ℚ) (H K : Matrix (Fin r) (Fin r) (Fin n → ℚ)) {T : Matrix I I F}
    (metric : H.map θ.equivFun.symm = T.submatrix e e) :
    decodeTableauForm θ e (writtenTableauShiftedForm lam H K) =
      decodeTableauForm θ e K - (3 * tableauShift lam r : ℚ) • T := by
  apply Matrix.ext
  intro i j
  have entry : θ.equivFun.symm (H (e.symm i) (e.symm j)) = T i j := by
    simpa only [Matrix.map_apply, submatrix_apply, e.apply_symm_apply] using
      congrFun₂ metric (e.symm i) (e.symm j)
  simp only [writtenTableauShiftedForm, decodeTableauForm, Matrix.sub_apply, Matrix.smul_apply,
    map_smul, map_sub, entry]

theorem tableauShift_le {lam : ℚ} (hlam : 0 ≤ lam) {r : ℕ} (hr : 0 < r) :
    tableauShift lam r ≤ lam/16 := by
  have hn : (1 : ℚ) ≤ r := by exact_mod_cast hr
  unfold tableauShift
  exact div_le_div_of_nonneg_left hlam (by norm_num) (by linarith)

theorem writtenTableauShiftedForm_between
    (θ : Basis (Fin n) ℚ F) (e : Fin r ≃ I) (lam : ℚ) (hlam : 0 < lam) (hr : 0 < r)
    (H K : Matrix (Fin r) (Fin r) (Fin n → ℚ)) {T : Matrix I I F}
    (metric : H.map θ.equivFun.symm = T.submatrix e e) (pos : TotPos T)
    (v : Place F)
    (lo : ((lam : ℝ)/2) • T.map v ≤ (decodeTableauForm θ e K).map v)
    (hi : (decodeTableauForm θ e K).map v ≤ (2*(lam : ℝ)) • T.map v) :
    let K₁ := decodeTableauForm θ e (writtenTableauShiftedForm lam H K)
    (((3*lam : ℚ) : ℝ)/12) • T.map v ≤ K₁.map v ∧ K₁.map v ≤
      (2*((3*lam : ℚ) : ℝ)/3) • T.map v := by
  dsimp only
  rw [writtenTableauShiftedForm_eq θ e lam H K metric]
  have map : (decodeTableauForm θ e K - (3 * tableauShift lam r : ℚ) • T).map v =
      (decodeTableauForm θ e K).map v - (3*(tableauShift lam r : ℝ)) • T.map v := by
    apply Matrix.ext
    intro i j
    simp [Rat.smul_def, map_ofNat]
  rw [map]
  push_cast
  have hp : (0 : ℝ) < tableauShift lam r := by exact_mod_cast tableauShift_pos hlam hr
  have hs : (tableauShift lam r : ℝ) ≤ (lam : ℝ)/16 := by
    exact_mod_cast tableauShift_le hlam.le hr
  have nonneg : 0 ≤ T.map v := (pos v).posSemidef.nonneg
  have g : 0 ≤ (((lam : ℝ)/4) - 3*(tableauShift lam r : ℝ)) • T.map v :=
    smul_nonneg (by linarith) nonneg
  have h : 0 ≤ (tableauShift lam r : ℝ) • T.map v := smul_nonneg hp.le nonneg
  constructor
  · linear_combination (norm := (apply le_of_eq; module)) lo + g
  · linear_combination (norm := (apply le_of_eq; module)) hi + (3 : ℝ) • h

end PrimeFiltration.OneField
