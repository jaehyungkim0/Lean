import PrimeFiltration.PeriodImprovementCountingMean
import PrimeFiltration.PeriodImprovementCovolume

namespace PrimeFiltration.OneField

open QL QL.Descent Matrix NumberField Module Real
open scoped ENNReal

section General

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : HermitianLattice E ι} [M.Full] {P : Matrix ι ι E} {χ : ι → E}

set_option maxHeartbeats 2600000 in
/-- First-moment estimate for large-degree plane lines under a Gaussian
with the specified bound for every widened exceptional variance. -/
theorem periodPlaneCount_le_of_shifted_bound
    {p : ℕ} (primePos : 0 < p) (dim : finrank ℚ E = n)
    (covol : intCovol E ≤ (√(p : ℝ))^(finrank ℚ E))
    {J : ℝ} (hJ : 0 ≤ J)
    (shifted : ∀ {s : ℝ}, 1 ≤ s → ∀ x : Place E → ℝ,
      (∑' z : 𝓞 E, ENNReal.ofReal (periodShearGamma (fun _ => s) (fun v => x v + v (z : E))))
        ≤ ENNReal.ofReal ((J*s)^n))
    (Ppos : TotPos P) (nz : χ ≠ 0) (mem : χ ∈ dualModule M.carrierModule)
    {s₁ w₀ B : ℝ} (ps : ∀ _ : Place E, 0 < s₁) (hs₁ : 1 ≤ s₁)
    (wpos : 0 < w₀) (hB : 1 ≤ B)
    (q : RankTwo.Query E) (r_gt : 1 < q.r) (large : √(finrank ℚ E : ℝ)*(q.r : ℝ)*w₀ ≤ B)
    (mass : ∀ (w : Place E → ℝ) (pos : ∀ v, 0 < w v), (∀ v, w₀ ≤ w v) →
      (periodStretchMetric Ppos nz pos).mass (sharpMod M.carrierModule) ≤ 3/2)
    {k : ℝ} (hk : 0 ≤ k) :
    let law := dualModLaw M.carrierModule (periodStretchMetric Ppos nz ps) 0
    let query (ξ : ι → E) : RankTwo.Query E := {q with t := ξ ⬝ᵥ axis P χ}
    law.prob {ξ | ∃ L : (query ξ).lat.Saturated, moduleRank L.1 = 1 ∧
      k ≤ (query ξ).lat.metric.degree L.1} ≤ ((17/2)*J^2*(p : ℝ)*Real.exp (-2*k)*B)^n := by
  intro law query
  let event : Set (dualModule M.carrierModule) := {ξ |
    ∃ L : (query ξ).lat.Saturated, moduleRank L.1 = 1 ∧ k ≤ (query ξ).lat.metric.degree L.1}
  change law.prob event ≤ _
  rcases Set.eq_empty_or_nonempty event with he | ⟨ξ₀,L₀,rk₀,dg₀⟩
  · rw [he, PMF.pr_empty]
    positivity
  let a : ℝ := √p
  let width := 2*(a*exp (-k))
  let d := √2*√(q.r : ℝ)*width
  have p_pos : (0 : ℝ) < p := Nat.cast_pos.2 primePos
  have a_pos : 0 < a := sqrt_pos.2 p_pos
  have a_one : 1 ≤ a := by
    dsimp only [a]
    exact (le_sqrt zero_le_one (Nat.cast_nonneg p)).2 (by
      rw [one_pow]; exact_mod_cast Nat.succ_le_iff.2 primePos)
  have rpos : (0 : ℝ) < q.r := Rat.cast_pos.2 q.r_pos
  have w_pos : 0 < width := by dsimp [width]; positivity
  have zexp : exp (2*k) ≤ q.r := periodPlaneCountExp_le (q := query ξ₀) rk₀ r_gt hk dg₀
  have exp_mul : 1 ≤ √(q.r : ℝ)*exp (-k) := by
    have b := Real.sqrt_le_sqrt zexp
    rw [show exp (2*k) = (exp k)^2 by rw [two_mul, exp_add, pow_two],
      sqrt_sq (exp_pos _).le] at b
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), one_mul]
    exact b
  have d_one : 1 ≤ d := by
    dsimp [d, width]
    calc
      (1 : ℝ) ≤ √2*2*a := by
        have sqrtOne : (1 : ℝ) ≤ √2 := (le_sqrt zero_le_one (by norm_num)).2 (by norm_num)
        nlinarith [one_le_mul_of_one_le_of_one_le sqrtOne a_one]
      _ ≤ (√2*2*a)*(√(q.r : ℝ)*exp (-k)) := le_mul_of_one_le_right (by positivity) exp_mul
      _ = _ := by ring
  have widthSq : width^2 = 4*(p : ℝ)*exp (-2*k) := by
    dsimp only [width, a]
    rw [mul_pow, mul_pow, sq_sqrt p_pos.le, pow_two (exp (-k)), ← exp_add]
    rw [show -k + -k = -2*k by ring]
    ring
  have npos : 0 < n := dim ▸ finrank_pos
  have below : (0 : ℝ) ≤ ((17/2)*J^2*(p : ℝ)*exp (-2*k)*B)^n := by positivity
  rw [← ENNReal.ofReal_le_ofReal_iff below, PMF.ofReal_pr, PMF.toOuterMeasure_apply]
  calc
    _ ≤ ∑' ξ : dualModule M.carrierModule, ∑' c : 𝓞 E, law ξ * ∑' z : 𝓞 E,
        periodPlaneCountTerm q.r width ((ξ : ι → E) ⬝ᵥ axis P χ) c z := by
      refine ENNReal.tsum_le_tsum fun ξ => Set.indicator_apply_le' (fun ⟨L,rk,dg⟩ => ?_) (fun _ => zero_le)
      rw [ENNReal.tsum_mul_left]
      exact le_mul_of_one_le_right zero_le (periodPlaneCountLine_le (q := query ξ) rk r_gt hk dg
        a_pos covol)
    _ ≤ ENNReal.ofReal (3/2*(J*B*width/√(q.r : ℝ))^n) * ENNReal.ofReal ((J*d)^n) := by
      rw [ENNReal.tsum_comm]
      refine (ENNReal.tsum_le_tsum (periodPlaneCountDenominator_le_of_shifted_bound
        Ppos nz mem ps dim hJ (shifted hs₁) wpos rpos w_pos hB large mass)).trans ?_
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact shifted d_one (fun _ => 0)
    _ = ENNReal.ofReal (3/2*(4*√2*J^2*(p : ℝ)*exp (-2*k)*B)^n) := by
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← mul_pow]
      congr 2
      have form : (J*B*width/√(q.r : ℝ))*(J*d) = √2*J^2*B*width^2 := by
        dsimp only [d]
        field_simp [show √(q.r : ℝ) ≠ 0 from (sqrt_pos.2 rpos).ne']
      rw [form, widthSq]
      ring
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal ?_
      have const : (6 : ℝ)*√2 ≤ 17/2 := by
        have h : √(2 : ℝ) ≤ 17/12 := (sqrt_le_left (by norm_num)).2 (by norm_num)
        linarith
      calc
        _ ≤ ((3/2 : ℝ)*(4*√2*J^2*(p : ℝ)*exp (-2*k)*B))^n := by
          rw [mul_pow (3/2 : ℝ)]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 3/2) npos.ne')
            (by positivity)
        _ ≤ _ := by
          apply pow_le_pow_left₀ (by positivity) _ _
          have e : (3/2 : ℝ)*(4*√2*J^2*(p : ℝ)*exp (-2*k)*B) = (6*√2*J^2)*(p : ℝ)*exp (-2*k)*B := by ring
          rw [e]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right const (sq_nonneg J)) p_pos.le) (exp_pos _).le) (zero_le_one.trans hB)

theorem periodPlaneCount_le_of_mass
    {p : ℕ} (primePos : 0 < p) (dim : finrank ℚ E = n)
    (covol : intCovol E ≤ (√(p : ℝ))^(finrank ℚ E))
    (shifted : ∀ {s : ℝ}, 1 ≤ s → ∀ x : Place E → ℝ,
      (∑' z : 𝓞 E, ENNReal.ofReal (periodShearGamma (fun _ => s) (fun v => x v + v (z : E))))
        ≤ ENNReal.ofReal ((2*s)^n))
    (Ppos : TotPos P) (nz : χ ≠ 0) (mem : χ ∈ dualModule M.carrierModule)
    {s₁ w₀ B : ℝ} (ps : ∀ _ : Place E, 0 < s₁) (hs₁ : 1 ≤ s₁)
    (wpos : 0 < w₀) (hB : 1 ≤ B)
    (q : RankTwo.Query E) (r_gt : 1 < q.r) (large : √(finrank ℚ E : ℝ)*(q.r : ℝ)*w₀ ≤ B)
    (mass : ∀ (w : Place E → ℝ) (pos : ∀ v, 0 < w v), (∀ v, w₀ ≤ w v) →
      (periodStretchMetric Ppos nz pos).mass (sharpMod M.carrierModule) ≤ 3/2)
    {k : ℝ} (hk : 0 ≤ k) :
    let law := dualModLaw M.carrierModule (periodStretchMetric Ppos nz ps) 0
    let query (ξ : ι → E) : RankTwo.Query E := {q with t := ξ ⬝ᵥ axis P χ}
    law.prob {ξ | ∃ L : (query ξ).lat.Saturated, moduleRank L.1 = 1 ∧
      k ≤ (query ξ).lat.metric.degree L.1} ≤ (34*(p : ℝ)*Real.exp (-2*k)*B)^n := by
  convert periodPlaneCount_le_of_shifted_bound primePos dim covol (by norm_num : (0 : ℝ) ≤ 2)
    shifted Ppos nz mem ps hs₁ wpos hB q r_gt large mass hk using 1
  norm_num

end General

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : HermitianLattice E ι} [M.Full] {P : Matrix ι ι E} {χ : ι → E}

theorem periodPlaneCount_le (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (Ppos : TotPos P) (nz : χ ≠ 0) (mem : χ ∈ dualModule M.carrierModule)
    {s₁ w₀ B : ℝ} (ps : ∀ _ : Place E, 0 < s₁) (hs₁ : 1 ≤ s₁)
    (wpos : 0 < w₀) (hB : 1 ≤ B)
    (q : RankTwo.Query E) (r_gt : 1 < q.r) (large : √(finrank ℚ E : ℝ)*(q.r : ℝ)*w₀ ≤ B)
    (mass : ∀ (w : Place E → ℝ) (pos : ∀ v, 0 < w v), (∀ v, w₀ ≤ w v) →
      (periodStretchMetric Ppos nz pos).mass (sharpMod M.carrierModule) ≤ 3/2)
    {k : ℝ} (hk : 0 ≤ k) :
    let law := dualModLaw M.carrierModule (periodStretchMetric Ppos nz ps) 0
    let query (ξ : ι → E) : RankTwo.Query E := {q with t := ξ ⬝ᵥ axis P χ}
    law.prob {ξ | ∃ L : (query ξ).lat.Saturated, moduleRank L.1 = 1 ∧
      k ≤ (query ξ).lat.metric.degree L.1} ≤ (34*(p : ℝ)*Real.exp (-2*k)*B)^n :=
  periodPlaneCount_le_of_mass (Fact.out : p.Prime).pos (by simpa using finrank_eq_card_basis θ)
    (periodIntegerCovol_le hz pres size) (fun hs => periodIntegerShiftedMass_le hz pres size hs)
    Ppos nz mem ps hs₁ wpos hB q r_gt large mass hk

end PrimeFiltration.OneField
