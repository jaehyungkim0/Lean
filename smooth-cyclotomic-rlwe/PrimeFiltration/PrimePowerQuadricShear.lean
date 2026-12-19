import PrimeFiltration.PrimePowerCovariance
import PrimeFiltration.PeriodImprovementSamplerValid

namespace PrimeFiltration

open QL QL.Descent OneField Matrix NumberField Module
open scoped MatrixOrder

variable {E ι ι' υ α : Type} {τ : α → Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Fintype ι] [Fintype ι'] [Fintype υ] [Fintype α] [LinearOrder α] [OrderBot α]
  [DecidableEq ι] [DecidableEq ι'] [∀ a, Fintype (τ a)]
  {C : Calculus E ι ι' υ α τ}

set_option maxHeartbeats 1000000 in
/-- The exceptional-direction metric is bounded by evaluating the quadric
comparison at one real flag of each place. -/
theorem primePowerShearAxis_bound (valid : C.Valid) {scale : ℕ} (hp : 0 < scale)
    {Θ lam I : ℚ} (hI : 0 < I) {χ : ι → E} {q G : Matrix ι ι E}
    (quadric : PeriodQuadricResult C Θ lam I χ q G) :
    χ ≠ 0 ∧ ∀ v : Place E, axisVal ((primePowerShearBase scale G).map v) (atPlace v χ) ≤
      ((128*scale*finrank ℚ E : ℕ) : ℝ) * ((Θ*lam : ℚ) : ℝ) / ((3/4 : ℝ) * I)^2 := by
  have hIR : (0 : ℝ) < I := Rat.cast_pos.2 hI
  have nz : χ ≠ 0 := by
    rintro rfl
    obtain ⟨x, hx⟩ := valid.exists_real (Classical.arbitrary (Place E))
    have cell := quadric.le_abs _ x hx
    rw [map_zero, zero_dotProduct, abs_zero] at cell
    exact cell.not_gt (by positivity)
  refine ⟨nz, fun v => ?_⟩
  let P := (primePowerShearBase scale G).map v
  let k : ℝ := (128*scale*finrank ℚ E : ℕ)
  have kpos : 0 < k := by
    have pp : 0 < 128*scale*finrank ℚ E := Nat.mul_pos (by positivity) finrank_pos
    exact Nat.cast_pos.2 pp
  have hP : P.PosDef := by
    change ((primePowerShearBase scale G).map v).PosDef
    rw [primePowerShearBase_map]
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
    change hermitianProduct ((primePowerShearBase scale G).map v) _ ≤ _
    rw [primePowerShearBase_map, hermitianProduct_smul]
    exact mul_le_mul_of_nonneg_left t kpos.le
  apply (le_div_iff₀ (by positivity : 0 < ((3/4 : ℝ)*I)^2)).2
  exact ((mul_le_mul_of_nonneg_left square (axisVal_pos hP zNe).le).trans
    (axisVal_mul_le hP zNe x)).trans upper


set_option maxHeartbeats 1400000 in
/-- The computed quadric scales give the axis bound used by the shear
trial and enough trace slack for the actual conductor-scaled query. -/
theorem primePowerQuadricShear_valid (valid : C.Valid) {scale Θ : ℕ} (hp : 0 < scale) (hΘ : 0 < Θ)
    {s : ℚ} (hs : 0 < s) {χ : ι → E} {q G : Matrix ι ι E}
    (large : 2048*(scale : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9 * (Θ : ℝ))
    (quadric : PeriodQuadricResult C Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s) χ q G) :
    χ ≠ 0 ∧
    (∀ v : Place E, axisVal ((primePowerShearBase scale G).map v) (atPlace v χ) ≤
      1/((finrank ℚ E : ℝ)*((Θ : ℝ)^11)^2)) ∧
    C.L.HasIntegralValues (q + sqf χ) ∧ TotPos (q + sqf χ) ∧ TotPos (primePowerShearWidth scale G χ) ∧
      ∑ v : Place E, (((primePowerShearWidth scale G χ).map v)⁻¹ * (q + sqf χ).map v).trace ≤
        3/(256*(scale : ℝ)) := by
  let n := finrank ℚ E
  let I := periodQuadricCenterScale Θ s
  let lam := periodQuadricLevel Θ s
  let μ := periodQuadricRoot Θ s
  let c : ℚ := 1/((Θ : ℚ)^12)^2
  have npos : 0 < n := finrank_pos
  have nR : (0 : ℝ) < n := Nat.cast_pos.2 npos
  have nOne : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_iff.2 npos)
  have Θpos : (0 : ℝ) < Θ := Nat.cast_pos.2 hΘ
  have ΘOne : (1 : ℝ) ≤ Θ := by exact_mod_cast (Nat.succ_le_iff.2 hΘ)
  have Θq : (1 : ℚ) ≤ Θ := by exact_mod_cast (Nat.succ_le_iff.2 hΘ)
  obtain ⟨_, hlam, hI, _, _, _⟩ := periodQuadricScales_spec hΘ hs
  have hLamR : (0 : ℝ) < lam := Rat.cast_pos.2 hlam
  have hμ : 0 < μ := by
    change 0 < (Θ : ℚ)^12 * μ at hI
    exact pos_of_mul_pos_right hI (pow_nonneg (zero_le_one.trans Θq) _)
  obtain ⟨nz, axis⟩ := primePowerShearAxis_bound valid hp hI quadric
  have bound (v : Place E) : axisVal ((primePowerShearBase scale G).map v) (atPlace v χ) ≤
      1/((n : ℝ)*((Θ : ℝ)^11)^2) := by
    have scaling : (I : ℝ)^2 = (Θ : ℝ)^24 * (lam : ℝ) := by
      dsimp [I, lam, periodQuadricCenterScale, periodQuadricLevel]
      push_cast
      ring
    have large' : (2048*(scale:ℝ)*(n:ℝ)^2)/(9*(Θ:ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).2 large
    apply (axis v).trans
    push_cast
    rw [mul_pow, scaling]
    change ((128*(scale : ℝ)*(n : ℝ))*((Θ : ℝ)*(lam : ℝ))) /
        ((3/4 : ℝ)^2*((Θ : ℝ)^24*(lam : ℝ))) ≤ _
    calc
      _ = (2048*(scale:ℝ)*(n:ℝ)^2)/(9*(Θ:ℝ)) * (1/((n:ℝ)*((Θ:ℝ)^11)^2)) := by
        field_simp
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) large'
  have wide (v : Place E) : axisVal ((primePowerShearBase scale G).map v) (atPlace v χ) ≤
      (primePowerShearVariance scale n : ℝ) := by
    have positive : 0 < primePowerShearVariance scale n := by dsimp [primePowerShearVariance]; positivity
    have one : (1 : ℝ) ≤ primePowerShearVariance scale n := by exact_mod_cast (Nat.succ_le_iff.2 positive)
    have h : (1 : ℝ) ≤ (n : ℝ)*((Θ : ℝ)^11)^2 := by
      exact one_le_mul_of_one_le_of_one_le nOne (one_le_pow₀ (one_le_pow₀ ΘOne))
    exact (bound v).trans ((div_le_one (by positivity)).2 h |>.trans one)
  have eq : (lam : E) • sqf (periodQuadricPsi I χ) = (c : E) • sqf χ :=
    periodQuadricChiSq_eq Θ hΘ hμ rfl χ
  have pos := quadric.positive
  have trace := quadric.trace
  change TotPos (q + (lam : E) • sqf (periodQuadricPsi I χ)) at pos
  change C.L.TraceCond (fun v => (q + (lam : E) • sqf (periodQuadricPsi I χ)).map v) G _ at trace
  rw [eq] at pos trace
  have cPos : 0 ≤ c := by positivity
  have cOne : c ≤ 1 :=
    (div_le_one (by positivity)).2 (one_le_pow₀ (one_le_pow₀ Θq))
  exact ⟨nz, bound, primePowerShearWidth_valid hp cPos cOne nz quadric.integral quadric.functional pos trace wide⟩

end PrimeFiltration
