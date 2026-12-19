import PrimeFiltration.PrimePowerRoundingGrid
import PrimeFiltration.EmbeddingPreparation

namespace PrimeFiltration

open QL OneField Module NumberField Matrix

/-- Convert the normalized trace-dual rows into coordinates of the trace dual. -/
noncomputable def primePowerDualCoordinates {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  of fun j i => primePowerSharpRows T j i / n

theorem primePowerDualCoordinates_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) :
    Poly Γ fun i => primePowerDualCoordinates (T i) := by
  let e := PolyEnum.fin hn
  apply Poly.lam e
  apply Poly.lam e.weaken
  exact (((primePowerSharpRows_poly hn hT).weaken.weaken.app Poly.var.weaken).app Poly.var).rat_div
    hn.toPoly.rat_natCast.weaken.weaken

/-- Extra binary precision sufficient for every trace-dual coordinate row. -/
noncomputable def primePowerDualExtra {n : ℕ} (m : ℕ) (T : Fin n → Fin n → Fin n → ℚ) : ℕ :=
  ceilLog ((m : ℚ) * ∑ j, ∑ i, |primePowerDualCoordinates T j i|)

theorem primePowerDualExtra_poly {Γ : Ctx} {m n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hm : Poly Γ m) (hn : PolyU Γ n) (hT : Poly Γ T) :
    PolyU Γ fun i => primePowerDualExtra (m i) (T i) := by
  let e := PolyEnum.fin hn
  have h := primePowerDualCoordinates_poly hn hT
  have total : Poly Γ fun i => ∑ j, ∑ b, |primePowerDualCoordinates (T i) j b| := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ e)
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ e.weaken)
    exact (((h.weaken.weaken.app Poly.var.weaken).app Poly.var).rat_abs)
  exact polyU_ceilLog (hm.rat_natCast.rat_mul total)

/-- Evaluate the trace dual in the same place order as the input table. -/
noncomputable def primePowerDualValues {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (values : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  of fun j w => evaluateAtApproximation (values w) (primePowerDualCoordinates T j)

theorem primePowerDualValues_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {values : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hV : Poly Γ values) :
    Poly Γ fun i => primePowerDualValues (T i) (values i) := by
  let e := PolyEnum.fin hn
  apply Poly.lam e
  apply Poly.lam e.weaken
  exact evaluateAtApproximation_poly (hV.weaken.weaken.app Poly.var)
    ((primePowerDualCoordinates_poly hn hT).weaken.weaken.app Poly.var.weaken)

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
  {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

theorem primePowerDualCoordinates_eq (hT : IsMultiplicationTable θ T) (j : Fin n) :
    θ.equivFun.symm (primePowerDualCoordinates T j) = θ.traceDual j := by
  have pos : 0 < (n : ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  calc
    θ.equivFun.symm (primePowerDualCoordinates T j) =
        ((n : ℚ)⁻¹ : ℚ) • θ.equivFun.symm (primePowerSharpRows T j) := by
      rw [← LinearEquiv.map_smul]
      congr 1
      ext i
      simp [primePowerDualCoordinates, div_eq_mul_inv, mul_comm]
    _ = θ.traceDual j := by
      rw [primePowerSharpRows_eq hT, inv_smul_smul₀ pos.ne']

theorem primePowerDualValues_error (hT : IsMultiplicationTable θ T) (m t : ℕ)
    (places : Fin n → Place F) (values : Matrix (Fin n) (Fin n) ℚ)
    (err : ∀ w i, |(values w i : ℝ) - places w (θ i)| ≤
      (m : ℝ) * (2⁻¹ : ℝ)^(t + primePowerDualExtra m T)) (j w : Fin n) :
    |(primePowerDualValues T values j w : ℝ) - places w (θ.traceDual j)| ≤ (2⁻¹ : ℝ)^t := by
  have approx := evaluateAtApproximation_error θ (places w) (values w)
    (primePowerDualCoordinates T j) (err w)
  rw [primePowerDualCoordinates_eq hT] at approx
  apply approx.trans
  let c (q : Fin n) := ∑ i, |(primePowerDualCoordinates T q i : ℝ)|
  let extra := primePowerDualExtra m T
  have cap : (m : ℝ) * ∑ q, c q ≤ (2 : ℝ)^extra := by
    have h : ((m : ℚ) * ∑ q, ∑ i, |primePowerDualCoordinates T q i|) ≤
        (2 : ℚ)^extra :=
      le_two_pow_ceilLog _
    have cast := Rat.cast_le (K := ℝ).mpr h
    push_cast at cast
    exact cast
  have row : c j ≤ ∑ q, c q := Finset.single_le_sum (f := c) (fun q _ => by dsimp [c]; positivity)
    (Finset.mem_univ j)
  have product : (m : ℝ) * c j ≤ (2 : ℝ)^extra :=
    (mul_le_mul_of_nonneg_left row (by positivity)).trans cap
  change ((m : ℝ) * (2⁻¹ : ℝ)^(t + extra)) * c j ≤ _
  calc
    _ = (2⁻¹ : ℝ)^t * (((m : ℝ) * c j) * (2⁻¹ : ℝ)^extra) := by rw [pow_add]; ring
    _ ≤ (2⁻¹ : ℝ)^t * ((2 : ℝ)^extra * (2⁻¹ : ℝ)^extra) := by gcongr
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]

end PrimeFiltration
