import PrimeFiltration.PrimePowerGaussianBasis
import PrimeFiltration.PrimePowerCovolume
import PrimeFiltration.PrimePowerCovariance
import PrimeFiltration.PeriodImprovementCount

namespace PrimeFiltration

open QL QL.Descent OneField Matrix NumberField Module Real

set_option maxHeartbeats 1500000 in
/-- The large-degree line probability estimate over the actual
odd-prime-power intermediate field. The covariance condition applies
to the same family of widened metrics used in the first moment. -/
theorem primePowerPlaneCount_le {p a : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (odd : 2 < p) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) [IsTotallyReal F]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : HermitianLattice F ι} [M.Full] {P : Matrix ι ι F} {χ : ι → F}
    (Ppos : TotPos P) (nz : χ ≠ 0) (mem : χ ∈ dualModule M.carrierModule)
    {s₁ w₀ B : ℝ} (ps : ∀ _ : Place F, 0 < s₁) (hs₁ : 1 ≤ s₁)
    (wpos : 0 < w₀) (hB : 1 ≤ B)
    (q : RankTwo.Query F) (r_gt : 1 < q.r) (large : √(finrank ℚ F : ℝ)*(q.r : ℝ)*w₀ ≤ B)
    (mass : ∀ (w : Place F → ℝ) (pos : ∀ v, 0 < w v), (∀ v, w₀ ≤ w v) →
      (periodStretchMetric Ppos nz pos).mass (sharpMod M.carrierModule) ≤ 3/2)
    {k : ℝ} (hk : 0 ≤ k) :
    let law := dualModLaw M.carrierModule (periodStretchMetric Ppos nz ps) 0
    let query (ξ : ι → F) : RankTwo.Query F := {q with t := ξ ⬝ᵥ axis P χ}
    law.prob {ξ | ∃ L : (query ξ).lat.Saturated, moduleRank L.1 = 1 ∧
      k ≤ (query ξ).lat.metric.degree L.1} ≤
      (34*(p : ℝ)*Real.exp (-2*k)*B)^(finrank ℚ F) :=
  periodPlaneCount_le_of_mass hp.out.pos rfl (primePowerIntegerCovol_le odd root F)
    (fun hs => primePowerIntegerShiftedMass_le odd root F hs)
    Ppos nz mem ps hs₁ wpos hB q r_gt large mass hk

set_option maxHeartbeats 1600000 in
/-- The widened-metric trace and no-positive-line hypotheses imply the
first-moment estimate with the actual base-prime trace scale. -/
theorem primePowerPlaneCount_le_of_covariance {p a t : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (odd : 2 < p) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) [IsTotallyReal F] (ht : 0 < t)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : HermitianLattice F ι} [M.Full] {P q₀ : Matrix ι ι F} {χ : ι → F}
    (Ppos : TotPos P) (nz : χ ≠ 0) (mem : χ ∈ dualModule M.carrierModule)
    {c d : ℚ} (hc : 0 ≤ c) (hd : 0 < d)
    (Kpos : TotPos (q₀+(c : F) • sqf χ))
    {H : Metric F ι} (hH : H.Over (q₀+(d : F) • sqf χ))
    (noLine : ∀ X : M.Saturated, moduleRank X.1 = 1 → H.degree X.1 ≤ 0)
    (trace : ∑ v : Place F, (((P.map v)⁻¹ * (q₀+(c : F) • sqf χ).map v).trace) ≤
      1/(128*((t*p^2 : ℕ) : ℝ)))
    {s₁ w₀ B : ℝ} (ps : ∀ _ : Place F, 0 < s₁) (hs₁ : 1 ≤ s₁)
    (wpos : 0 < w₀) (hB : 1 ≤ B)
    (q : RankTwo.Query F) (r_gt : 1 < q.r) (large : √(finrank ℚ F : ℝ)*(q.r : ℝ)*w₀ ≤ B)
    (width : ∀ v : Place F, axisVal (P.map v) (atPlace v χ) +
      (primePowerShearVariance (t*p^2) (finrank ℚ F) : ℝ)*(d : ℝ)/2 ≤ w₀^2)
    {k : ℝ} (hk : 0 ≤ k) :
    let law := dualModLaw M.carrierModule (periodStretchMetric Ppos nz ps) 0
    let query (ξ : ι → F) : RankTwo.Query F := {q with t := ξ ⬝ᵥ axis P χ}
    law.prob {ξ | ∃ L : (query ξ).lat.Saturated, moduleRank L.1 = 1 ∧
      k ≤ (query ξ).lat.metric.degree L.1} ≤
      (34*(p : ℝ)*Real.exp (-2*k)*B)^(finrank ℚ F) := by
  refine primePowerPlaneCount_le odd root F Ppos nz mem ps hs₁ wpos hB q r_gt large ?_ hk
  intro w wp wge
  exact primePowerStretchMass_le (by omega) root F ht Ppos nz hc hd Kpos hH noLine trace wp
    (fun v => (width v).trans (pow_le_pow_left₀ wpos.le (wge v) 2))

end PrimeFiltration
