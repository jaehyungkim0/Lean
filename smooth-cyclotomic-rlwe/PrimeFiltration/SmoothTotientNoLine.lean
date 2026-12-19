import PrimeFiltration.PrimePowerQuadricShear
import PrimeFiltration.PrimePowerFirstMoment
import PrimeFiltration.PeriodImprovementCountScales
import PrimeFiltration.PeriodImprovementLineSpec

import PrimeFiltration.SmoothTotientFirstMoment

namespace PrimeFiltration

open QL QL.Descent QL.RankTwo OneField Matrix NumberField Module Real

variable {m n : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} [IsTotallyReal E]
    {I U V α : Type} {τ : α → Type} [Fintype I] [Fintype U] [Fintype V] [Fintype α]
    [LinearOrder α] [OrderBot α] [DecidableEq I] [DecidableEq U] [∀ a, Fintype (τ a)]
    {C : Calculus E I U V α τ}

set_option maxHeartbeats 2500000 in
/-- If the corrected quadric has no positive line, the ideal improvement
draw gives a plane with a high-degree line with probability at most 1/8. -/
theorem smoothImprovementNoLine_pr (root : IsPrimitiveRoot ζ m)
    (valid : C.Valid) {Θ : ℕ} (large : 264 ≤ Θ) (pol : IsPow2 (Θ : ℚ))
    {s : ℚ} (hs : 0 < s) {q G : Matrix I I E} {χ : I → E}
    (axisBudget : 2048*((finrank ℚ E*m^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (budget : (17/2)*(4*√(finrank ℚ E : ℝ))^2*(m : ℝ)*exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound (finrank ℚ E*m) (finrank ℚ E) Θ ≤ 1/8)
    (quadric : PeriodQuadricResult C Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s) χ q G)
    (noLine : ∀ X : C.L.Saturated, moduleRank X.1 = 1 →
      (Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)).degree X.1 ≤ 0) :
    let dp := Nat.mul_pos (finrank_pos (R := ℚ) (M := E)) (pow_pos (NeZero.pos m) 2)
    let W := primePowerShearWidth (finrank ℚ E*m^2) G χ
    let good := (primePowerQuadricShear_valid valid dp (by omega : 0 < Θ) hs axisBudget quadric).2.2.2.2.1
    let P := primePowerShearBase (finrank ℚ E*m^2) G
    let query (ξ : I → E) : Query E := writtenImprovementPlaneRead θ Θ pol (θ.equivFun (ξ ⬝ᵥ axis P χ))
    (dualModLaw C.L.carrierModule (Metric.ofE W good) 0).prob {ξ |
      ∃ L : (query ξ).lat.Saturated, moduleRank L.1 = 1 ∧
        periodImprovementKappa Θ ≤ (query ξ).lat.metric.degree L.1} ≤ 1/8 := by
  intro dp W good P query
  let N := finrank ℚ E
  let R := (Θ : ℚ)^11
  let I₀ := periodQuadricCenterScale Θ s
  let lam := periodQuadricLevel Θ s
  let d := periodImprovementLineCorrection Θ
  let c : ℚ := 1/((Θ : ℚ)^12)^2
  let H := Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)
  let B := periodImprovementCountBound (finrank ℚ E*m) N Θ
  let w₀ := periodImprovementWidth (finrank ℚ E*m) N Θ
  let v₁ := √(primePowerShearVariance (finrank ℚ E*m^2) N : ℝ)
  let plane₀ := writtenImprovementPlaneRead θ Θ pol 0
  have Θpos : 0 < Θ := by omega
  have Npos : 0 < N := finrank_pos
  have pTrace (v : Place E) : (P.map v).PosDef := by
    rw [primePowerShearBase_map]
    exact (quadric.trace.pos v).smul (by positivity)
  obtain ⟨nz, axisBound, _, _, _, _⟩ := primePowerQuadricShear_valid valid dp Θpos hs axisBudget quadric
  let : C.L.toHermitianLattice.Full := C.L.full
  have rEq : plane₀.r = R := by change ((Θ^11 : ℕ) : ℚ) = _; rw [Nat.cast_pow]
  have rGt : 1 < plane₀.r := by
    rw [rEq]
    have h : 1 < Θ := by omega
    have hq : (1 : ℚ) < Θ := by exact_mod_cast h
    exact one_lt_pow₀ hq (by decide)
  have ⟨_, _, Ipos, _, _, _⟩ := periodQuadricScales_spec Θpos hs
  have muPos : 0 < periodQuadricRoot Θ s := pos_of_mul_pos_right Ipos (by positivity)
  have corr : (lam : E) • sqf (periodQuadricPsi I₀ χ) = (c : E) • sqf χ :=
    periodQuadricChiSq_eq Θ Θpos muPos rfl χ
  have pos := quadric.positive
  have tr := quadric.trace.sum_trace_le (c := 128*(finrank ℚ E*m^2)) (by positivity)
  change TotPos (q+(lam : E) • sqf (periodQuadricPsi I₀ χ)) at pos
  rw [corr] at pos
  have tr' : ∑ v : Place E, (((P.map v)⁻¹*(q+(c : E) • sqf χ).map v).trace) ≤
      1/(128*((finrank ℚ E*m^2 : ℕ) : ℝ)) := by
    rw [← corr]
    simpa only [P, N, primePowerShearBase, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow] using tr
  have dPos := (periodImprovementLineBounds Θpos hs).1
  have cPos : 0 ≤ c := by dsimp [c]; positivity
  have wpos : 0 < w₀ := periodImprovementWidth_pos (Nat.mul_pos Npos (NeZero.pos m)) Npos Θpos
  have width (v : Place E) : axisVal (P.map v) (atPlace v χ) +
      (primePowerShearVariance (finrank ℚ E*m^2) N : ℝ)*(d : ℝ)/2 ≤ w₀^2 := by
    have hscale : ((finrank ℚ E*m^2 : ℕ) : ℝ) ≤ ((finrank ℚ E*m : ℕ) : ℝ)^2 := by
      have tt : (1 : ℝ) ≤ finrank ℚ E := by exact_mod_cast Nat.succ_le_iff.mpr Npos
      push_cast
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ tt two_ne_zero) (sq_nonneg _)
    have var : (primePowerShearVariance (finrank ℚ E*m^2) N : ℝ) ≤
        (periodShearVariance (finrank ℚ E*m) N : ℝ) := by
      unfold primePowerShearVariance periodShearVariance
      push_cast at hscale ⊢
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num)) (by positivity)
    have leVar := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right var (Rat.cast_nonneg.mpr dPos.le)) (by norm_num : (0 : ℝ) ≤ 2)
    exact (add_le_add (axisBound v) leVar).trans (periodImprovementWidth_ge Npos Θpos)
  have vOne : 1 ≤ v₁ := by
    apply (le_sqrt zero_le_one (Nat.cast_nonneg _)).2
    rw [one_pow]
    have σpos : 0 < primePowerShearVariance (finrank ℚ E*m^2) N := by dsimp [primePowerShearVariance]; positivity
    exact_mod_cast Nat.succ_le_iff.2 σpos
  have pv : ∀ _ : Place E, 0 < v₁ := fun _ => one_pos.trans_le vOne
  have BOne : 1 ≤ B := by
    dsimp [B, periodImprovementCountBound]
    exact le_add_of_nonneg_right (by positivity)
  have Bw : √(finrank ℚ E : ℝ)*(plane₀.r : ℝ)*w₀ ≤ B := by
    rw [rEq, Rat.cast_pow, Rat.cast_natCast]
    exact (periodImprovementWidth_eqBound Npos Θpos).le
  have Hwidth : Metric.ofE W good = periodStretchMetric pTrace nz pv := by
    apply Metric.ext
    funext v
    change W.map v = stretch (P.map v) (atPlace v χ) (v₁^2)
    rw [primePowerShearWidth_map, Real.sq_sqrt (Nat.cast_nonneg _)]
  have query_eq (ξ : I → E) : query ξ = {plane₀ with t := ξ ⬝ᵥ axis P χ} := by
    exact congrArg (fun t => {plane₀ with t := t}) (θ.equivFun.symm_apply_apply _)
  rw [Hwidth]
  simp_rw [query_eq]
  have HOver : H.Over (q+(d : E) • sqf χ) := Metric.over_ofE _ _
  refine (smoothPlaneCount_le_of_covariance root E pTrace nz quadric.functional
    cPos dPos pos HOver noLine tr' pv vOne wpos BOne plane₀ rGt Bw width
    (periodImprovementKappa_spec large).1).trans ?_
  have hbase : 0 ≤ (17/2)*(4*√(finrank ℚ E : ℝ))^2*(m : ℝ)*exp (-2*periodImprovementKappa Θ)*B := by positivity
  exact (pow_le_pow_left₀ hbase budget _).trans
    (pow_le_of_le_one (by norm_num) (by norm_num) Npos.ne')

set_option maxHeartbeats 2500000 in
/-- If the corrected quadric has no positive line, the ideal improvement
draw gives a plane with a high-degree line with probability at most 1/8. -/
theorem smoothImprovementNoLine_pr_at (root : IsPrimitiveRoot ζ m)
    (degree : ℕ) (dim : finrank ℚ E = degree)
    (valid : C.Valid) {Θ : ℕ} (large : 264 ≤ Θ) (pol : IsPow2 (Θ : ℚ))
    {s : ℚ} (hs : 0 < s) {q G : Matrix I I E} {χ : I → E}
    (axisBudget : 2048*((degree*m^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (budget : (17/2)*(4*√(degree : ℝ))^2*(m : ℝ)*exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound (degree*m) degree Θ ≤ 1/8)
    (quadric : PeriodQuadricResult C Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s) χ q G)
    (noLine : ∀ X : C.L.Saturated, moduleRank X.1 = 1 →
      (Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)).degree X.1 ≤ 0) :
    let dp := Nat.mul_pos (dim ▸ finrank_pos) (pow_pos (NeZero.pos m) 2)
    let W := primePowerShearWidth (degree*m^2) G χ
    let good := (primePowerQuadricShear_valid valid dp (by omega : 0 < Θ) hs axisBudget quadric).2.2.2.2.1
    let P := primePowerShearBase (degree*m^2) G
    let query (ξ : I → E) : Query E := writtenImprovementPlaneRead θ Θ pol (θ.equivFun (ξ ⬝ᵥ axis P χ))
    (dualModLaw C.L.carrierModule (Metric.ofE W good) 0).prob {ξ |
      ∃ L : (query ξ).lat.Saturated, moduleRank L.1 = 1 ∧
        periodImprovementKappa Θ ≤ (query ξ).lat.metric.degree L.1} ≤ 1/8 := by
  subst degree
  exact smoothImprovementNoLine_pr (θ := θ) root valid large pol hs axisBudget budget quadric noLine

theorem smoothImprovementNoLine_budget {m n Θ : ℕ}
    (hm : 0 < m) (hn : 0 < n) (large : 264 ≤ Θ)
    (bound : (131072*n^3*m^2)^2 ≤ Θ) :
    (17/2)*(4*√(n : ℝ))^2*(m : ℝ)*exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound (n*m) n Θ ≤ 1/8 := by
  let c : ℝ := (n : ℝ)^3*(m : ℝ)^2
  let T : ℝ := Θ
  have one (j : ℕ) (jpos : 0 < j) : (1 : ℝ) ≤ j := by
    exact_mod_cast Nat.succ_le_iff.mpr jpos
  have mOne := one m hm
  have nOne := one n hn
  have tLarge : (1 : ℝ) ≤ T := one Θ (by omega)
  have root : 131072*c ≤ √T := by
    apply (Real.le_sqrt (by positivity) (zero_le_one.trans tLarge)).mpr
    have h : ((131072*n^3*m^2 : ℕ) : ℝ)^2 ≤ T := by
      dsimp [T]
      exact_mod_cast bound
    push_cast at h
    convert h using 1
    dsimp only [c]
    ring
  have rp : 0 < √T := Real.sqrt_pos.mpr (zero_lt_one.trans_le tLarge)
  have tp : 0 < T := zero_lt_one.trans_le tLarge
  have pc : (n : ℝ)*(m : ℝ) ≤ c := by
    dsimp [c]
    exact mul_le_mul (le_self_pow₀ nOne (by decide)) (le_self_pow₀ mOne (by decide))
      (by positivity) (by positivity)
  have small : (c / √T) ≤ 1 / 131072 := by
    rw [div_le_iff₀ rp]
    linarith
  have powLe : √T ≤ T^4 := by
    have sqrt_le : √T ≤ T := (Real.sqrt_le_left tp.le).mpr (le_self_pow₀ tLarge two_ne_zero)
    exact sqrt_le.trans (le_self_pow₀ tLarge (by decide))
  have ps : ((n : ℝ)*(m : ℝ))/T^4 ≤ c/√T :=
    (div_le_div_of_nonneg_left (by positivity) rp powLe).trans
      (div_le_div_of_nonneg_right pc rp.le)
  rw [(periodImprovementKappa_spec large).2, periodImprovementCountBound]
  push_cast
  have factor : (17/2 : ℝ)*(4*√(n : ℝ))^2*(m : ℝ) = 136*(n : ℝ)*(m : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [factor]
  change 136*(n : ℝ)*m*((3/2)/T^4)*(1+34*((n : ℝ)*m)*n*T^3*√T) ≤ _
  have split : 136*(n : ℝ)*m*((3/2)/T^4)*(1+34*((n : ℝ)*m)*n*T^3*√T) =
      204*(((n : ℝ)*(m : ℝ))/T^4) + 6936*(c/√T) := by
    field_simp [tp.ne', rp.ne']
    dsimp [c]
    ring_nf
    rw [Real.sq_sqrt tp.le]
    ring
  rw [split]
  linarith

end PrimeFiltration
