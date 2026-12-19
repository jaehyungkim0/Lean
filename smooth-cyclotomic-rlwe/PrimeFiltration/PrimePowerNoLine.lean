import PrimeFiltration.PrimePowerQuadricShear
import PrimeFiltration.PrimePowerFirstMoment
import PrimeFiltration.PeriodImprovementCountScales
import PrimeFiltration.PeriodImprovementLineSpec

namespace PrimeFiltration

open QL QL.Descent QL.RankTwo OneField Matrix NumberField Module Real

variable {p a t n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} [IsTotallyReal E]
    {I U V α : Type} {τ : α → Type} [Fintype I] [Fintype U] [Fintype V] [Fintype α]
    [LinearOrder α] [OrderBot α] [DecidableEq I] [DecidableEq U] [∀ a, Fintype (τ a)]
    {C : Calculus E I U V α τ}

set_option maxHeartbeats 2500000 in
/-- If the corrected quadric has no positive line, the ideal improvement
draw gives a plane with a high-degree line with probability at most 1/8. -/
theorem primePowerImprovementNoLine_pr (odd : 2 < p) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (ht : 0 < t)
    (valid : C.Valid) {Θ : ℕ} (large : 264 ≤ Θ) (pol : IsPow2 (Θ : ℚ))
    {s : ℚ} (hs : 0 < s) {q G : Matrix I I E} {χ : I → E}
    (axisBudget : 2048*((t*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (budget : 34*(p : ℝ)*exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound (t*p) (finrank ℚ E) Θ ≤ 1/8)
    (quadric : PeriodQuadricResult C Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s) χ q G)
    (noLine : ∀ X : C.L.Saturated, moduleRank X.1 = 1 →
      (Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)).degree X.1 ≤ 0) :
    let dp := Nat.mul_pos ht (pow_pos (Fact.out : p.Prime).pos 2)
    let W := primePowerShearWidth (t*p^2) G χ
    let good := (primePowerQuadricShear_valid valid dp (by omega : 0 < Θ) hs axisBudget quadric).2.2.2.2.1
    let P := primePowerShearBase (t*p^2) G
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
  let B := periodImprovementCountBound (t*p) N Θ
  let w₀ := periodImprovementWidth (t*p) N Θ
  let v₁ := √(primePowerShearVariance (t*p^2) N : ℝ)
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
  have tr := quadric.trace.sum_trace_le (c := 128*(t*p^2)) (by positivity)
  change TotPos (q+(lam : E) • sqf (periodQuadricPsi I₀ χ)) at pos
  rw [corr] at pos
  have tr' : ∑ v : Place E, (((P.map v)⁻¹*(q+(c : E) • sqf χ).map v).trace) ≤
      1/(128*((t*p^2 : ℕ) : ℝ)) := by
    rw [← corr]
    simpa only [P, N, primePowerShearBase, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow] using tr
  have dPos := (periodImprovementLineBounds Θpos hs).1
  have cPos : 0 ≤ c := by dsimp [c]; positivity
  have wpos : 0 < w₀ := periodImprovementWidth_pos (Nat.mul_pos ht (Fact.out : p.Prime).pos) Npos Θpos
  have width (v : Place E) : axisVal (P.map v) (atPlace v χ) +
      (primePowerShearVariance (t*p^2) N : ℝ)*(d : ℝ)/2 ≤ w₀^2 := by
    have hscale : ((t*p^2 : ℕ) : ℝ) ≤ ((t*p : ℕ) : ℝ)^2 := by
      have tt : (1 : ℝ) ≤ t := by exact_mod_cast Nat.succ_le_iff.mpr ht
      push_cast
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ tt two_ne_zero) (sq_nonneg _)
    have var : (primePowerShearVariance (t*p^2) N : ℝ) ≤
        (periodShearVariance (t*p) N : ℝ) := by
      unfold primePowerShearVariance periodShearVariance
      push_cast at hscale ⊢
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num)) (by positivity)
    have leVar := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right var (Rat.cast_nonneg.mpr dPos.le)) (by norm_num : (0 : ℝ) ≤ 2)
    exact (add_le_add (axisBound v) leVar).trans (periodImprovementWidth_ge Npos Θpos)
  have vOne : 1 ≤ v₁ := by
    apply (le_sqrt zero_le_one (Nat.cast_nonneg _)).2
    rw [one_pow]
    have σpos : 0 < primePowerShearVariance (t*p^2) N := by dsimp [primePowerShearVariance]; positivity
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
  refine (primePowerPlaneCount_le_of_covariance odd root E ht pTrace nz quadric.functional
    cPos dPos pos HOver noLine tr' pv vOne wpos BOne plane₀ rGt Bw width
    (periodImprovementKappa_spec large).1).trans ?_
  have hbase : 0 ≤ 34*(p : ℝ)*exp (-2*periodImprovementKappa Θ)*B := by positivity
  exact (pow_le_pow_left₀ hbase budget _).trans
    (pow_le_of_le_one (by norm_num) (by norm_num) Npos.ne')

/-- A polynomial threshold dominates the line-count bound. Its absolute
exponent is independent of the base prime and of the conductor. -/
theorem primePowerImprovementNoLine_budget {p t n Θ : ℕ}
    (hp : 0 < p) (ht : 0 < t) (hn : 0 < n) (large : 264 ≤ Θ)
    (bound : (32768*t*p^2*n)^2 ≤ Θ) :
    34*(p : ℝ)*exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound (t*p) n Θ ≤ 1/8 := by
  let c : ℝ := (t : ℝ)*(p : ℝ)^2*(n : ℝ)
  let T : ℝ := Θ
  have one (j : ℕ) (jpos : 0 < j) : (1 : ℝ) ≤ j := by
    exact_mod_cast Nat.succ_le_iff.mpr jpos
  have tOne := one t ht
  have pOne := one p hp
  have nOne := one n hn
  have cOne : 1 ≤ c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le tOne (one_le_pow₀ pOne)) nOne
  have tLarge : (1 : ℝ) ≤ T := one Θ (by omega)
  have root : 32768*c ≤ √T := by
    apply (Real.le_sqrt (by positivity) (zero_le_one.trans tLarge)).mpr
    have h : ((32768*t*p^2*n : ℕ) : ℝ)^2 ≤ T := by
      dsimp [T]
      exact_mod_cast bound
    push_cast at h
    convert h using 1
    dsimp only [c]
    ring
  have rp : 0 < √T := Real.sqrt_pos.mpr (zero_lt_one.trans_le tLarge)
  have tp : 0 < T := zero_lt_one.trans_le tLarge
  have pc : (p : ℝ) ≤ c := by
    dsimp [c]
    calc
      _ ≤ (p : ℝ)^2 := le_self_pow₀ pOne two_ne_zero
      _ ≤ (t : ℝ)*(p : ℝ)^2 := le_mul_of_one_le_left (by positivity) tOne
      _ ≤ _ := le_mul_of_one_le_right (by positivity) nOne
  have small : (c / √T) ≤ 1 / 32768 := by
    rw [div_le_iff₀ rp]
    linarith
  have powLe : √T ≤ T^4 := by
    have sqrt_le : √T ≤ T := (Real.sqrt_le_left tp.le).mpr (le_self_pow₀ tLarge two_ne_zero)
    exact sqrt_le.trans (le_self_pow₀ tLarge (by decide))
  have ps : (p : ℝ)/T^4 ≤ c/√T :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg p) rp powLe).trans
      (div_le_div_of_nonneg_right pc rp.le)
  rw [(periodImprovementKappa_spec large).2, periodImprovementCountBound]
  push_cast
  change 34*(p : ℝ)*((3/2)/T^4)*(1+34*((t : ℝ)*p)*n*T^3*√T) ≤ _
  have split : 34*(p : ℝ)*((3/2)/T^4)*(1+34*((t : ℝ)*p)*n*T^3*√T) =
      51*((p : ℝ)/T^4) + 1734*(c/√T) := by
    field_simp [tp.ne', rp.ne']
    dsimp [c]
    ring_nf
    rw [Real.sq_sqrt tp.le]
    ring
  rw [split]
  linarith

/-- The same polynomial threshold also leaves enough room for the
exceptional-direction covariance of the actual sampling instance. -/
theorem primePowerImprovementAxisBudget {p t n Θ : ℕ}
    (hp : 0 < p) (ht : 0 < t)
    (bound : (32768*t*p^2*n)^2 ≤ Θ) :
    2048*((t*p^2 : ℕ) : ℝ)*(n : ℝ)^2 ≤ 9*(Θ : ℝ) := by
  let e : ℝ := (t*p^2 : ℕ)
  have en : 1 ≤ e := by
    dsimp [e]
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.mul_pos ht (pow_pos hp _))
  have h : ((32768 : ℝ)*e*n)^2 ≤ Θ := by
    have eq : ((32768*t*p^2*n : ℕ) : ℝ) = (32768 : ℝ)*e*n := by
      dsimp only [e]
      push_cast
      ring
    rw [← eq]
    exact_mod_cast bound
  change 2048*e*(n : ℝ)^2 ≤ 9*(Θ : ℝ)
  have hn : 0 ≤ (n : ℝ)^2 := sq_nonneg _
  have e2 : e ≤ e^2 := le_self_pow₀ en two_ne_zero
  have leE := mul_le_mul_of_nonneg_right e2 hn
  nlinarith only [h, leE, mul_nonneg (sq_nonneg e) hn]

end PrimeFiltration
