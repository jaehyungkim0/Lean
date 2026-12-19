import PrimeFiltration.PeriodImprovementAxis

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix Module NumberField

variable {E ι ι' υ α : Type} {τ : α → Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Fintype ι] [Fintype ι'] [Fintype υ] [Fintype α] [LinearOrder α] [OrderBot α]
  [DecidableEq ι] [DecidableEq ι'] [∀ a, Fintype (τ a)]
  {C : Calculus E ι ι' υ α τ}

set_option maxHeartbeats 1400000 in
/-- The computed quadric scales give the axis bound used by the shear
trial and enough trace slack for the actual conductor-scaled query. -/
theorem periodQuadricShear_valid (valid : C.Valid) {p Θ : ℕ} (hp : 0 < p) (hΘ : 0 < Θ)
    {s : ℚ} (hs : 0 < s) {χ : ι → E} {q G : Matrix ι ι E}
    (large : 2048*(p : ℝ)^2*(finrank ℚ E : ℝ)^2 ≤ 9 * (Θ : ℝ))
    (quadric : PeriodQuadricResult C Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s) χ q G) :
    χ ≠ 0 ∧
    (∀ v : Place E, axisVal ((periodShearBase p G).map v) (atPlace v χ) ≤
      1/((finrank ℚ E : ℝ)*((Θ : ℝ)^11)^2)) ∧
    C.L.HasIntegralValues (q + sqf χ) ∧ TotPos (q + sqf χ) ∧ TotPos (periodShearWidth p G χ) ∧
      ∑ v : Place E, (((periodShearWidth p G χ).map v)⁻¹ * (q + sqf χ).map v).trace ≤
        1/(2^6*(p : ℝ)^2) := by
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
  obtain ⟨nz, axis⟩ := periodShearAxis_bound valid hp hI quadric
  have bound (v : Place E) : axisVal ((periodShearBase p G).map v) (atPlace v χ) ≤
      1/((n : ℝ)*((Θ : ℝ)^11)^2) := by
    have scale : (I : ℝ)^2 = (Θ : ℝ)^24 * (lam : ℝ) := by
      dsimp [I, lam, periodQuadricCenterScale, periodQuadricLevel]
      push_cast
      ring
    have large' : (2048*(p:ℝ)^2*(n:ℝ)^2)/(9*(Θ:ℝ)) ≤ 1 :=
      (div_le_one (by positivity)).2 large
    apply (axis v).trans
    push_cast
    rw [mul_pow, scale]
    change ((128*(p : ℝ)^2*(n : ℝ))*((Θ : ℝ)*(lam : ℝ))) /
        ((3/4 : ℝ)^2*((Θ : ℝ)^24*(lam : ℝ))) ≤ _
    calc
      _ = (2048*(p:ℝ)^2*(n:ℝ)^2)/(9*(Θ:ℝ)) * (1/((n:ℝ)*((Θ:ℝ)^11)^2)) := by
        field_simp
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) large'
  have wide (v : Place E) : axisVal ((periodShearBase p G).map v) (atPlace v χ) ≤
      (periodShearVariance p n : ℝ) := by
    have positive : 0 < periodShearVariance p n := by dsimp [periodShearVariance]; positivity
    have one : (1 : ℝ) ≤ periodShearVariance p n := by exact_mod_cast (Nat.succ_le_iff.2 positive)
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
  exact ⟨nz, bound, periodShearWidth_valid hp cPos cOne nz quadric.integral quadric.functional pos trace wide⟩

end PrimeFiltration.OneField
