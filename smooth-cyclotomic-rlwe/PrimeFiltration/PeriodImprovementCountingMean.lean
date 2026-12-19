import PrimeFiltration.PeriodImprovementCountingTerms

namespace PrimeFiltration.OneField

open QL QL.Descent Matrix NumberField Module Real
open scoped ENNReal

section General

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : HermitianLattice E ι} [M.Full] {P : Matrix ι ι E} {χ : ι → E}

set_option maxHeartbeats 2100000 in
theorem periodPlaneCountDenominator_le_of_shifted_bound
    (Ppos : TotPos P) (nz : χ ≠ 0) (mem : χ ∈ dualModule M.carrierModule)
    {s₁ w₀ r width B : ℝ} (ps : ∀ _ : Place E, 0 < s₁) (dim : finrank ℚ E = n)
    {J : ℝ} (hJ : 0 ≤ J)
    (shifted : ∀ x : Place E → ℝ, (∑' z : 𝓞 E, ENNReal.ofReal
      (periodShearGamma (fun _ => s₁) (fun v => x v + v (z : E)))) ≤ ENNReal.ofReal ((J*s₁)^n))
    (wpos : 0 < w₀) (rpos : 0 < r) (hwidth : 0 < width) (hB : 1 ≤ B)
    (large : √(finrank ℚ E : ℝ)*r*w₀ ≤ B)
    (mass : ∀ (w : Place E → ℝ) (pos : ∀ v, 0 < w v), (∀ v, w₀ ≤ w v) →
      (periodStretchMetric Ppos nz pos).mass (sharpMod M.carrierModule) ≤ 3/2)
    (c : 𝓞 E) :
    let law := dualModLaw M.carrierModule (periodStretchMetric Ppos nz ps) 0
    ∑' ξ : dualModule M.carrierModule, law ξ * ∑' z : 𝓞 E,
      periodPlaneCountTerm r width ((ξ : ι → E) ⬝ᵥ axis P χ) c z ≤
      ENNReal.ofReal (3/2*(J*B*width/√r)^n) *
        ENNReal.ofReal (periodShearGamma (fun _ => √2*√r*width) (fun v : Place E => 0+v (c : E))) := by
  intro law
  rcases eq_or_ne c 0 with rfl | hc
  · simp [periodPlaneCountTerm]
  have hc' : (c : E) ≠ 0 := fun e => hc (Subtype.ext e)
  obtain ⟨s, hs, hr⟩ : ∃ s : ℝ, 0 < s ∧ r = s^2 :=
    ⟨√r, sqrt_pos.2 rpos, (sq_sqrt rpos.le).symm⟩
  rw [hr] at large ⊢
  rw [sqrt_sq hs.le]
  have Bpos := one_pos.trans_le hB
  have hp := periodPlaneCountWidths_le hs hwidth hc' wpos.le Bpos large
  rw [dim] at hp
  let W (v : Place E) := max (B*width/(s*|v c|)) w₀
  have pw (v : Place E) : 0 < W v := wpos.trans_le (le_max_right _ _)
  have hw (v : Place E) : width/(s*|v c|) ≤ W v :=
    le_max_of_le_left (by gcongr; exact le_mul_of_one_le_left hwidth.le hB)
  have key := periodPlaneCountTerm_le hs hwidth hc' hw
  set m : ℝ := mean fun v : Place E => (v c)^2/(s*width)^2 with hm
  calc
    _ ≤ ∑' ξ : dualModule M.carrierModule,
        ENNReal.ofReal (exp (-π*m))*(law ξ*∑' z : 𝓞 E,
          ENNReal.ofReal (periodShearGamma W fun v => v ((ξ : ι → E) ⬝ᵥ axis P χ-(z : E)/c))) := by
      refine ENNReal.tsum_le_tsum fun ξ => ?_
      rw [mul_left_comm, ← ENNReal.tsum_mul_left (a := .ofReal _)]
      gcongr with z
      exact key _ z
    _ ≤ ENNReal.ofReal (exp (-π*m)) * ENNReal.ofReal
          (3/2*J^n*(∏ v : Place E, |v c|)*∏ v, W v) := by
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact periodShearMeanValue_of_shifted_bound Ppos nz pw ps mem dim hJ shifted
        (mass W pw (fun _ => le_max_right _ _)) hc'
    _ ≤ _ := by
      have hm0 : 0 ≤ m := mean_nonneg fun v => by positivity
      have half : (mean fun v : Place E => (0+v c)^2/(√2*s*width)^2) = 1/2*m := by
        rw [hm, ← mean_mul_left]
        congr 1 with v
        rw [mul_assoc, mul_pow (√2), sq_sqrt zero_le_two, zero_add]
        ring
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), periodShearGamma,
        half, mul_assoc J B, mul_div_assoc J, mul_pow J, mul_assoc _ (∏ v : Place E, |v c|)]
      refine ENNReal.ofReal_le_ofReal ?_
      have piHalf : π/2 ≤ π-1/2 := by linarith [pi_gt_three]
      calc
        _ ≤ exp (-π*m)*(3/2*J^n*((B*width/s)^n*exp (m/2))) := by gcongr
        _ = 3/2*(J^n*(B*width/s)^n)*exp (-((π-1/2)*m)) := by
          rw [show -((π-1/2)*m) = -π*m+m/2 by ring, exp_add]
          ring
        _ ≤ 3/2*(J^n*(B*width/s)^n)*exp (-(π/2*m)) := by gcongr
        _ = _ := by congr 2; ring

theorem periodPlaneCountDenominator_le_of_mass
    (Ppos : TotPos P) (nz : χ ≠ 0) (mem : χ ∈ dualModule M.carrierModule)
    {s₁ w₀ r width B : ℝ} (ps : ∀ _ : Place E, 0 < s₁) (dim : finrank ℚ E = n)
    (shifted : ∀ x : Place E → ℝ, (∑' z : 𝓞 E, ENNReal.ofReal
      (periodShearGamma (fun _ => s₁) (fun v => x v + v (z : E)))) ≤ ENNReal.ofReal ((2*s₁)^n))
    (wpos : 0 < w₀) (rpos : 0 < r) (hwidth : 0 < width) (hB : 1 ≤ B)
    (large : √(finrank ℚ E : ℝ)*r*w₀ ≤ B)
    (mass : ∀ (w : Place E → ℝ) (pos : ∀ v, 0 < w v), (∀ v, w₀ ≤ w v) →
      (periodStretchMetric Ppos nz pos).mass (sharpMod M.carrierModule) ≤ 3/2)
    (c : 𝓞 E) :
    let law := dualModLaw M.carrierModule (periodStretchMetric Ppos nz ps) 0
    ∑' ξ : dualModule M.carrierModule, law ξ * ∑' z : 𝓞 E,
      periodPlaneCountTerm r width ((ξ : ι → E) ⬝ᵥ axis P χ) c z ≤
      ENNReal.ofReal (3/2*(2*B*width/√r)^n) *
        ENNReal.ofReal (periodShearGamma (fun _ => √2*√r*width) (fun v : Place E => 0+v (c : E))) :=
  periodPlaneCountDenominator_le_of_shifted_bound Ppos nz mem ps dim (by norm_num : (0 : ℝ) ≤ 2) shifted wpos rpos hwidth hB large mass c

end General

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : HermitianLattice E ι} [M.Full] {P : Matrix ι ι E} {χ : ι → E}

theorem periodPlaneCountDenominator_le (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (Ppos : TotPos P) (nz : χ ≠ 0) (mem : χ ∈ dualModule M.carrierModule)
    {s₁ w₀ r width B : ℝ} (ps : ∀ _ : Place E, 0 < s₁) (hs₁ : 1 ≤ s₁)
    (wpos : 0 < w₀) (rpos : 0 < r) (hwidth : 0 < width) (hB : 1 ≤ B)
    (large : √(finrank ℚ E : ℝ)*r*w₀ ≤ B)
    (mass : ∀ (w : Place E → ℝ) (pos : ∀ v, 0 < w v), (∀ v, w₀ ≤ w v) →
      (periodStretchMetric Ppos nz pos).mass (sharpMod M.carrierModule) ≤ 3/2)
    (c : 𝓞 E) :
    let law := dualModLaw M.carrierModule (periodStretchMetric Ppos nz ps) 0
    ∑' ξ : dualModule M.carrierModule, law ξ * ∑' z : 𝓞 E,
      periodPlaneCountTerm r width ((ξ : ι → E) ⬝ᵥ axis P χ) c z ≤
      ENNReal.ofReal (3/2*(2*B*width/√r)^n) *
        ENNReal.ofReal (periodShearGamma (fun _ => √2*√r*width) (fun v : Place E => 0+v (c : E))) :=
  periodPlaneCountDenominator_le_of_mass Ppos nz mem ps (by simpa using finrank_eq_card_basis θ)
    (periodIntegerShiftedMass_le hz pres size hs₁) wpos rpos hwidth hB large mass c

end PrimeFiltration.OneField
