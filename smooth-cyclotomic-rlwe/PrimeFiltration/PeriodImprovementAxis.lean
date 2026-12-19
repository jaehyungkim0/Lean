import PrimeFiltration.PeriodImprovementShear

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix NumberField Module
open scoped MatrixOrder

variable {E ι ι' υ α : Type} {τ : α → Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Fintype ι] [Fintype ι'] [Fintype υ] [Fintype α] [LinearOrder α] [OrderBot α]
  [DecidableEq ι] [DecidableEq ι'] [∀ a, Fintype (τ a)]
  {C : Calculus E ι ι' υ α τ}

set_option maxHeartbeats 1000000 in
/-- The exceptional-direction metric is bounded by evaluating the quadric
comparison at one real flag of each place. -/
theorem periodShearAxis_bound (valid : C.Valid) {p : ℕ} (hp : 0 < p)
    {Θ lam I : ℚ} (hI : 0 < I) {χ : ι → E} {q G : Matrix ι ι E}
    (quadric : PeriodQuadricResult C Θ lam I χ q G) :
    χ ≠ 0 ∧ ∀ v : Place E, axisVal ((periodShearBase p G).map v) (atPlace v χ) ≤
      ((128*p^2*finrank ℚ E : ℕ) : ℝ) * ((Θ*lam : ℚ) : ℝ) / ((3/4 : ℝ) * I)^2 := by
  have hIR : (0 : ℝ) < I := Rat.cast_pos.2 hI
  have nz : χ ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := valid.exists_real (Classical.arbitrary (Place E))
    have cell := quadric.le_abs _ x hx
    rw [map_zero, zero_dotProduct, abs_zero] at cell
    exact cell.not_gt (by positivity)
  refine ⟨nz, fun v => ?_⟩
  let P := (periodShearBase p G).map v
  let k : ℝ := (128*p^2*finrank ℚ E : ℕ)
  have kpos : 0 < k := by
    have pp : 0 < 128*p^2*finrank ℚ E := Nat.mul_pos (by positivity) finrank_pos
    exact Nat.cast_pos.2 pp
  have hP : P.PosDef := by
    change ((periodShearBase p G).map v).PosDef
    rw [periodShearBase_map]
    exact (quadric.trace.pos v).smul kpos
  have zNe : atPlace v χ ≠ 0 := mt (atPlace_eq_zero v).1 nz
  obtain ⟨x, hx⟩ := valid.exists_real v
  have square : ((3/4 : ℝ) * I)^2 ≤ (atPlace v χ ⬝ᵥ x)^2 := by
    rw [← sq_abs (atPlace v χ ⬝ᵥ x)]
    exact pow_le_pow_left₀ (by positivity) (quadric.le_abs v x hx) 2
  have upper : x ⬝ᵥ P *ᵥ x ≤ k * ((Θ*lam : ℚ) : ℝ) := by
    have t : hermitianProduct (G.map v) (fun i => (x i : ℂ)) ≤ ((Θ*lam : ℚ) : ℝ) :=
      quadric.trace.herm_le hx
    have eq : hermitianProduct P (fun i => (x i : ℂ)) = x ⬝ᵥ P *ᵥ x :=
      hermitianProduct_ofReal _ _
    rw [← eq]
    change hermitianProduct ((periodShearBase p G).map v) _ ≤ _
    rw [periodShearBase_map, hermitianProduct_smul]
    exact mul_le_mul_of_nonneg_left t kpos.le
  apply (le_div_iff₀ (by positivity : 0 < ((3/4 : ℝ)*I)^2)).2
  exact ((mul_le_mul_of_nonneg_left square (axisVal_pos hP zNe).le).trans
    (axisVal_mul_le hP zNe x)).trans upper

end PrimeFiltration.OneField
