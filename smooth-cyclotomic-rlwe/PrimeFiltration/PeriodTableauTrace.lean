import PrimeFiltration.PeriodTableauResidual
import QL.LinAlg.Positive.Sup

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix Module NumberField
open scoped MatrixOrder

private theorem tableau_trace_bound {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {H D : Matrix I I ℝ} (hH : H.PosSemidef) (hD : D.PosDef) {m : ℝ}
    (mpos : 0 < m) (rankBound : H.rank ≤ m) :
    let G := (2*m) • H + (2 * Fintype.card I : ℝ) • D
    G.PosDef ∧ (G⁻¹ * (H + D)).trace ≤ 1 := by
  let G := (2*m) • H + (2 * Fintype.card I : ℝ) • D
  have pos : G.PosDef := (hD.smul (by positivity)).posSemidef_add (hH.smul (by positivity))
  have low := Matrix.trace_inv_mul_le_rank pos hH (x := (2*m)⁻¹) <| by
    change H ≤ (2*m)⁻¹ • ((2*m) • H + (2 * Fintype.card I : ℝ) • D)
    rw [smul_add, inv_smul_smul₀ (by positivity), le_add_iff_nonneg_right]
    exact smul_nonneg (by positivity) (smul_nonneg (by positivity) hD.posSemidef.nonneg)
  have rest := Matrix.trace_inv_mul_le_card pos (K := D) (x := (2 * Fintype.card I : ℝ)⁻¹) <| by
    change D ≤ (2 * Fintype.card I : ℝ)⁻¹ • ((2*m) • H + (2 * Fintype.card I : ℝ) • D)
    rw [smul_add, inv_smul_smul₀ (by positivity), le_add_iff_nonneg_left]
    exact smul_nonneg (by positivity) (smul_nonneg (by positivity) hH.nonneg)
  have first : (2*m)⁻¹ * H.rank ≤ 1/2 := (inv_mul_le_iff₀ (by positivity)).2 (by linarith)
  have second : (2 * Fintype.card I : ℝ)⁻¹ * Fintype.card I = 1/2 := by field_simp
  refine ⟨pos, ?_⟩
  rw [Matrix.mul_add, trace_add]
  linarith

/-- The trace majorant weights the low-rank covariance by its accumulated
rank bound and the positive residual by the full dimension. -/
def tableauTraceMajorant {E I : Type} [Field E] [Fintype I] (m : ℕ)
    (H K : Matrix I I E) : Matrix I I E :=
  ((2*m : ℕ) : ℚ) • H + ((2 * Fintype.card I : ℕ) : ℚ) • (K - H)

variable {E I J W α : Type} {κ : α → Type} [Field E] [NumberField E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W]
    [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (κ a)]

set_option maxHeartbeats 950000 in
/-- Once the remaining form is positive with the indicated upper metric
bound, the covariance yields the library's intrinsic trace condition. -/
theorem tableauTraceMajorant_spec (C : Calculus E I J W α κ) (valid : C.Valid)
    {s i : ℕ} {b : ℚ} {K₁ : Matrix I I E} {A : ℕ → Matrix I I E}
    (inv : TableauSumInv C s b K₁ A i) (hb : 0 ≤ b) (hm : 0 < i*s)
    (K : Matrix I I E) {cap : ℝ} {S : ℚ} (hS : 0 < S)
    (restPos : ∀ v : Place E, (K.map v - (tableauSum C K₁ A i).2.map v).PosDef)
    (restUpper : ∀ v : Place E, K.map v - (tableauSum C K₁ A i).2.map v ≤ cap • C.L.T.map v)
    (budget : 2 * ((i*s : ℕ) : ℝ) * ((s : ℝ)*b) + (2 * Fintype.card I : ℝ) * cap ≤ S) :
    C.L.TraceCond (fun v => K.map v) (tableauTraceMajorant (i*s) (tableauSum C K₁ A i).2 K) S := by
  have := valid.nonempty
  let H := (tableauSum C K₁ A i).2
  let G := tableauTraceMajorant (i*s) H K
  let m : ℝ := (i*s : ℕ)
  have mpos : 0 < m := by dsimp [m]; exact_mod_cast hm
  have mapG (v : Place E) : G.map v = (2*m) • H.map v + (2 * Fintype.card I : ℝ) • (K.map v - H.map v) := by
    ext a c
    simp [G, tableauTraceMajorant, m, Rat.smul_def, mul_assoc, map_ofNat]
  have hH (v : Place E) : (H.map v).PosSemidef := by
    apply nonneg_iff_posSemidef.1
    simpa only [H, Matrix.map_zero _ (map_zero v)] using inv.covariance_nonneg v
  have trace (v : Place E) := tableau_trace_bound (hH v)
    (show (K.map v - H.map v).PosDef from restPos v) mpos (by
      dsimp only [m]
      exact_mod_cast inv.covariance_rank v)
  refine ⟨fun v => mapG v ▸ (trace v).1, hS, fun v => ?_, fun v => ?_⟩
  · change ((G.map v)⁻¹ * K.map v).trace ≤ 1
    rw [mapG]
    simpa only [add_sub_cancel] using (trace v).2
  · apply supForm_le (Rat.cast_nonneg.2 hS.le)
    intro q hq
    have low := (le_supForm (C.L.compact v) _ hq).trans (inv.covariance_sup v)
    have low' : hermitianProduct (H.map v) q ≤ (s : ℝ)*b :=
      low.trans (mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.2 hb))
        (sub_le_self _ (by positivity)))
    have rest : hermitianProduct (K.map v - H.map v) q ≤ cap := by
      simpa only [hermitianProduct_smul, C.L.unit v q hq, mul_one] using
        hermitianProduct_mono (restUpper v) q
    rw [mapG, map_add, Pi.add_apply, hermitianProduct_smul, hermitianProduct_smul]
    exact (add_le_add (mul_le_mul_of_nonneg_left low' (by positivity))
      (mul_le_mul_of_nonneg_left rest (by positivity))).trans budget

end PrimeFiltration.OneField
