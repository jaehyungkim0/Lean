import PrimeFiltration.PeriodImprovementCount
import PrimeFiltration.PeriodImprovementCountScales
import PrimeFiltration.PeriodImprovementLineSpec

namespace PrimeFiltration.OneField

open QL QL.Descent QL.RankTwo Matrix NumberField Module Real

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]
    {I U V α : Type} {τ : α → Type} [Fintype I] [Fintype U] [Fintype V] [Fintype α]
    [LinearOrder α] [OrderBot α] [DecidableEq I] [DecidableEq U] [∀ a, Fintype (τ a)]
    {C : Calculus E I U V α τ}

set_option maxHeartbeats 2500000 in
/-- If the corrected quadric has no positive line, the ideal improvement
draw gives a plane with a high-degree line with probability at most 1/8. -/
theorem periodImprovementNoLine_pr (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (valid : C.Valid) {Θ : ℕ} (large : 264 ≤ Θ) (pol : IsPow2 (Θ : ℚ))
    {s : ℚ} (hs : 0 < s) {q G : Matrix I I E} {χ : I → E}
    (axisBudget : 2048*(p : ℝ)^2*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (budget : 34*(p : ℝ)*exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound p (finrank ℚ E) Θ ≤ 1/8)
    (quadric : PeriodQuadricResult C Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s) χ q G)
    (noLine : ∀ X : C.L.Saturated, moduleRank X.1 = 1 →
      (Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)).degree X.1 ≤ 0) :
    let hp := (Fact.out : p.Prime).pos
    let W := periodShearWidth p G χ
    let good := (periodQuadricShear_valid valid hp (by omega : 0 < Θ) hs axisBudget quadric).2.2.2.2.1
    let P := periodShearBase p G
    let query (ξ : I → E) : Query E := writtenImprovementPlaneRead θ Θ pol (θ.equivFun (ξ ⬝ᵥ axis P χ))
    (dualModLaw C.L.carrierModule (Metric.ofE W good) 0).prob {ξ |
      ∃ L : (query ξ).lat.Saturated, moduleRank L.1 = 1 ∧
        periodImprovementKappa Θ ≤ (query ξ).lat.metric.degree L.1} ≤ 1/8 := by
  intro hp W good P query
  let N := finrank ℚ E
  let R := (Θ : ℚ)^11
  let I₀ := periodQuadricCenterScale Θ s
  let lam := periodQuadricLevel Θ s
  let d := periodImprovementLineCorrection Θ
  let c : ℚ := 1/((Θ : ℚ)^12)^2
  let H := Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)
  let B := periodImprovementCountBound p N Θ
  let w₀ := periodImprovementWidth p N Θ
  let v₁ := √(periodShearVariance p N : ℝ)
  let plane₀ := writtenImprovementPlaneRead θ Θ pol 0
  have Θpos : 0 < Θ := by omega
  have Npos : 0 < N := finrank_pos
  have pTrace (v : Place E) : (P.map v).PosDef := by
    rw [periodShearBase_map]
    exact (quadric.trace.pos v).smul (by have := hp; positivity)
  obtain ⟨nz, axisBound, _, _, _, _⟩ := periodQuadricShear_valid valid hp Θpos hs axisBudget quadric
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
  have tr := quadric.trace.sum_trace_le (c := 128*p^2) (by positivity)
  change TotPos (q+(lam : E) • sqf (periodQuadricPsi I₀ χ)) at pos
  rw [corr] at pos
  have tr' : ∑ v : Place E, (((P.map v)⁻¹*(q+(c : E) • sqf χ).map v).trace) ≤
      1/(128*(p : ℝ)^2) := by
    rw [← corr]
    simpa only [P, N, periodShearBase, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow] using tr
  have dPos := (periodImprovementLineBounds Θpos hs).1
  have cPos : 0 ≤ c := by dsimp [c]; positivity
  have wpos : 0 < w₀ := periodImprovementWidth_pos hp Npos Θpos
  have width (w : Place E → ℝ) (wPos : ∀ v, 0 < w v) (le : ∀ v, w₀ ≤ w v) :
      (periodStretchMetric pTrace nz wPos).mass (sharpMod C.L.carrierModule) ≤ 3/2 := by
    have HOver : H.Over (q+(d : E) • sqf χ) := Metric.over_ofE _ _
    refine periodStretchMass_le hz pTrace nz cPos dPos pos HOver noLine tr' wPos fun v => ?_
    apply (add_le_add_left (axisBound v) _).trans
    exact (periodImprovementWidth_ge Npos Θpos).trans (pow_le_pow_left₀ wpos.le (le v) 2)
  have vOne : 1 ≤ v₁ := by
    apply (le_sqrt zero_le_one (Nat.cast_nonneg _)).2
    rw [one_pow]
    have σpos : 0 < periodShearVariance p N := by dsimp [periodShearVariance]; positivity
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
    rw [periodShearWidth_map, Real.sq_sqrt (Nat.cast_nonneg _)]
  have query_eq (ξ : I → E) : query ξ = {plane₀ with t := ξ ⬝ᵥ axis P χ} := by
    exact congrArg (fun t => {plane₀ with t := t}) (θ.equivFun.symm_apply_apply _)
  rw [Hwidth]
  simp_rw [query_eq]
  refine (periodPlaneCount_le hz pres size pTrace nz quadric.functional pv vOne wpos BOne plane₀ rGt Bw width
    (periodImprovementKappa_spec large).1).trans ?_
  have hbase : 0 ≤ 34*(p : ℝ)*exp (-2*periodImprovementKappa Θ)*B := by positivity
  have hn : 0 < n := by
    have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
    exact dim ▸ Npos
  exact (pow_le_pow_left₀ hbase budget _).trans
    (pow_le_of_le_one (by norm_num) (by norm_num) hn.ne')

end PrimeFiltration.OneField
