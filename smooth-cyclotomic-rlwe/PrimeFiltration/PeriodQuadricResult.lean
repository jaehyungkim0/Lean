import PrimeFiltration.PeriodQuadricPositiveLine

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix NumberField
open scoped MatrixOrder

variable {E ι ι' υ α : Type} {τ : α → Type} [Field E] [NumberField E]
  [Fintype ι] [Fintype ι'] [Fintype υ] [Fintype α] [LinearOrder α] [OrderBot α]
  [DecidableEq ι] [DecidableEq ι'] [∀ a, Fintype (τ a)]
  {C : Calculus E ι ι' υ α τ}

/-- The intrinsic outputs of the quadric stage. The full corrected metric
is the integral form plus the scaled square of the sampled functional. -/
structure PeriodQuadricResult (C : Calculus E ι ι' υ α τ) (Θ lam I : ℚ)
    (χ : ι → E) (F G : Matrix ι ι E) : Prop where
  symmetric : F.IsSymm
  integral : C.L.HasIntegralValues F
  functional : χ ∈ dualModule C.L.carrierModule
  vanishes : ∀ y, C.IsFlag y → y ⬝ᵥ F *ᵥ y = 0
  positive : TotPos (F + (lam : E) • sqf (periodQuadricPsi I χ))
  sup_le : ∀ v : Place E, supFun (C.L.P v) (atPlace v χ) ≤ 5/4 * I
  le_abs : ∀ v : Place E, ∀ x : ι → ℝ, (fun i => (x i : ℂ)) ∈ C.L.P v →
    3/4 * I ≤ |atPlace v χ ⬝ᵥ x|
  trace : C.L.TraceCond (fun v => (F + (lam : E) • sqf (periodQuadricPsi I χ)).map v) G (Θ*lam)
  lines : ∀ y, y ≠ 0 →
    0 < (Metric.ofE _ positive).degree (C.L.line y).1 → C.Pure y

variable [IsTotallyReal E] [∀ a, DecidableEq (τ a)]

set_option maxHeartbeats 1200000 in
theorem periodQuadricResult_of_rounding (valid : C.Valid) {Θ lam I : ℚ} (hI : 0 < I) (hlam : 0 < lam)
    {χ : ι → E} {η : ∀ a, τ a → E} {ρ : α → ℚ} {major : ∀ a, MForm E (τ a)}
    {F' G : Matrix ι ι E}
    (rounded : C.L.Rounded C.lift₀ C.L'.T (I/4) ((I : E) • C.psi₀) χ)
    (passed : C.fil.Passed C.L.T (periodQuadricLowSet C) ρ (periodQuadricVanishing C I lam χ) η)
    (good : ∀ a, a ≠ ⊥ → (C.fil.L a).IsMajorized (major a))
    (hρ : ∀ a, a ≠ ⊥ → (C.eps a : ℝ) * Real.sqrt (major a).s ≤ ρ a)
    (lowCap : (2 * ∑ a ∈ periodQuadricLowSet C, (ρ a : ℝ)) ≤ (lam : ℝ)/16)
    (highCap : (2 * ∑ a ∈ periodQuadricHighSet C, (ρ a : ℝ)) ≤ tableauShift lam (Fintype.card ι))
    (Fint : C.L.HasIntegralValues F')
    (changeHigh : F' - C.fil.rounded (periodQuadricLowSet C) η ∈ C.high)
    (lower : TotLe ((tableauShift lam (Fintype.card ι) : E) • C.L.T)
      (F' + (lam : E) • sqf (periodQuadricPsi I χ)))
    (trace : C.L.TraceCond (fun v => (F' + (lam : E) • sqf (periodQuadricPsi I χ)).map v) G (Θ*lam)) :
    PeriodQuadricResult C Θ lam I χ F' G := by
  classical
  let ψ := periodQuadricPsi I χ
  let V := periodQuadricVanishing C I lam χ
  let Ψ := (lam : E) • sqf ψ
  let K₀ := (lam : E) • C.Q ψ + C.fil.error (periodQuadricLowSet C) V η
  obtain ⟨_, Ford, _, inHigh, bounds⟩ := periodQuadricLowInput_correct valid hI hlam rounded passed lowCap
  have initial : TotLe ((((lam/2 : ℚ)) : E) • C.L.T) K₀ :=
    smul_totLe_iff.2 fun v => by
      rw [Rat.cast_div, Rat.cast_ofNat]
      exact (bounds v).1
  have sigma := tableauShift_pos hlam (two_pos.trans_le valid.two_le_card)
  obtain ⟨pos, unchanged⟩ := periodQuadricHighOutput sigma inHigh changeHigh lower
  obtain ⟨ord, vanishes⟩ := periodQuadricFlagVanishing valid Ford changeHigh
  have ref := (valid.reference (periodQuadricPsi_absLe hI rounded)).2.2.2
  have hIR : (0 : ℝ) < I := Rat.cast_pos.2 hI
  have scale (v : Place E) : atPlace v χ = (I : ℝ) • atPlace v ψ := by
    simp only [ψ, periodQuadricPsi, map_smulₛₗ, smul_smul]
    rw [show v (((1/I : ℚ)) : E) = ((1/I : ℚ) : ℝ) from map_ratCast v _,
      Rat.cast_div, Rat.cast_one, mul_one_div_cancel hIR.ne', one_smul]
  refine ⟨valid.mem_space.1 (Calculus.ord_le_space 2 ord), Fint, rounded.mem, vanishes, pos,
    ?_, ?_, trace, fun y hy hd => ?_⟩
  · intro v
    refine supFun_le (by positivity) fun p hp => ?_
    rw [scale, map_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hIR.le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((ref v).1 p hp) hIR.le
  · intro v x hx
    rw [scale, smul_dotProduct, smul_eq_mul, abs_mul, abs_of_pos hIR, mul_comm]
    exact mul_le_mul_of_nonneg_left ((ref v).2 x hx) hIR.le
  · exact periodQuadricPure_of_degree_pos valid hlam pos unchanged initial lower good hρ lowCap highCap hy hd

end PrimeFiltration.OneField
