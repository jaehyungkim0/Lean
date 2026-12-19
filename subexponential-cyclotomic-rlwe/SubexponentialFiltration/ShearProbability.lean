import PrimeFiltration.SmoothTotientFirstMoment
import PrimeFiltration.PeriodImprovementLineGeometry

namespace SubexponentialFiltration

open QL QL.Descent Matrix NumberField Module PrimeFiltration OneField
open scoped ENNReal

variable {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K] {ζ : K}
  (F : IntermediateField ℚ K) [IsTotallyReal F]
  {ι : Type} [Fintype ι] [DecidableEq ι] {M : HermitianLattice F ι} [M.Full]
  {P q₀ : Matrix ι ι F} {χ : ι → F}

/-- First-moment control with a polynomial cutoff independent of the aspect
ratio. The construction needs the stated small axis variance for that
independent choice. The existing cyclotomic first-moment theorem supplies
the Gaussian and lattice counting arguments. -/
theorem smallVariancePlaneCount (root : IsPrimitiveRoot ζ m)
    (Ppos : TotPos P) (nz : χ ≠ 0) (mem : χ ∈ dualModule M.carrierModule)
    {c : ℚ} (hc : 0 < c) (Kpos : TotPos (q₀+(c : F) • sqf χ))
    (noLine : ∀ X : M.Saturated, moduleRank X.1 = 1 →
      (Metric.ofE _ Kpos).degree X.1 ≤ 0)
    (trace : ∑ v : Place F, (((P.map v)⁻¹ * (q₀+(c : F) • sqf χ).map v).trace) ≤
      1/(128*((finrank ℚ F*m^2 : ℕ) : ℝ)))
    {s₁ : ℝ} (hs₁ : 1 ≤ s₁)
    (q : RankTwo.Query F) (r_gt : 1 < q.r)
    (hx : 4096 * (finrank ℚ F : ℝ) * m ≤ (q.x : ℝ))
    (width : ∀ v : Place F, axisVal (P.map v) (atPlace v χ) +
      (primePowerShearVariance (finrank ℚ F*m^2) (finrank ℚ F) : ℝ)*(c : ℝ)/2 ≤
        (1 / (finrank ℚ F * (q.r : ℝ)^2))) :
    let law := dualModLaw M.carrierModule
      (periodStretchMetric Ppos nz (fun _ => zero_lt_one.trans_le hs₁)) 0
    let query (ξ : ι → F) : RankTwo.Query F := {q with t := ξ ⬝ᵥ axis P χ}
    law.prob {ξ | ∃ L : (query ξ).lat.Saturated, moduleRank L.1 = 1 ∧
      q.kappa - Real.log (3/2)/2 ≤ (query ξ).lat.metric.degree L.1} ≤ 1/16 := by
  intro law query
  let N : ℝ := finrank ℚ F
  let w₀ : ℝ := 1 / (√N * (q.r : ℝ))
  have hN : 0 < N := Nat.cast_pos.2 finrank_pos
  have hN1 : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := F))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos m)
  have hr : (0 : ℝ) < q.r := Rat.cast_pos.2 q.r_pos
  have hq : (0 : ℝ) < q.x := Rat.cast_pos.2 (zero_lt_one.trans_le q.one_le_x)
  have hw : 0 < w₀ := by dsimp [w₀]; positivity
  have hwSq : w₀^2 = 1 / (N * (q.r : ℝ)^2) := by
    dsimp [w₀]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hN.le]
  have hw₁ : √N * (q.r : ℝ) * w₀ ≤ 1 := by
    dsimp [w₀]
    field_simp
    exact le_rfl
  have hk : 0 ≤ q.kappa - Real.log (3/2)/2 := by
    unfold RankTwo.Query.kappa
    have hlarge : (3/2 : ℝ) ≤ q.x := by
      nlinarith [one_le_mul_of_one_le_of_one_le hN1 hm1]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3/2) hlarge]
  have he : Real.exp (-2 * (q.kappa - Real.log (3/2)/2)) = (3/2) / (q.x : ℝ) := by
    rw [show -2 * (q.kappa - Real.log (3/2)/2) = Real.log (3/2) - Real.log q.x by
      unfold RankTwo.Query.kappa
      ring, Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log hq]
  have hbase : (17/2)*(4*√N)^2*(m : ℝ)*Real.exp (-2*(q.kappa-Real.log (3/2)/2))*1 ≤ 1/16 := by
    rw [he, mul_one, mul_pow, Real.sq_sqrt hN.le]
    field_simp
    nlinarith [mul_nonneg hN.le (show (0 : ℝ) ≤ m by positivity)]
  have bound := smoothPlaneCount_le_of_covariance root F (M := M) Ppos nz mem
    hc.le hc Kpos (Metric.over_ofE _ _) noLine trace (fun _ => zero_lt_one.trans_le hs₁)
    hs₁ hw (B := 1) le_rfl q r_gt hw₁ (fun v => hwSq.symm ▸ width v) hk
  refine bound.trans ?_
  have nonneg : 0 ≤ (17/2)*(4*√N)^2*(m : ℝ)*Real.exp (-2*(q.kappa-Real.log (3/2)/2))*1 := by positivity
  exact (pow_le_pow_left₀ nonneg hbase _).trans
    (pow_le_of_le_one (by norm_num) (by norm_num) (finrank_pos (R := ℚ) (M := F)).ne')

end SubexponentialFiltration
