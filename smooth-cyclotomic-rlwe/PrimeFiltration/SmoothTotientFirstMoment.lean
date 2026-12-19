import PrimeFiltration.SmoothTotientDiscriminant
import PrimeFiltration.SmoothTotientGaussian
import PrimeFiltration.PrimePowerFirstMoment

namespace PrimeFiltration

open QL QL.Descent OneField Matrix NumberField Module Real
open scoped ENNReal

theorem cyclotomic_sharp_integral {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (F : IntermediateField ℚ K)
    {x : F} (hx : x ∈ sharp F) : IsIntegral ℤ ((m : F) * x) := by
  let n := finrank ℚ F
  have nq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have nf : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  obtain ⟨y, rfl⟩ := mul_left_surjective₀ nf x
  have tr_eq (z : F) : tr ((n : F) * y * z) = Algebra.trace ℚ F (y*z) := by
    rw [tr_apply, mul_assoc, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_div_cancel_left₀ _ nq]
  have cleared : IsIntegral ℤ ((m : F) * y) := by
    apply cyclotomic_clearIntermediateTraceDual root F
    intro z hz
    obtain ⟨a, ha⟩ := QL.mem_sharp.mp hx z hz
    rw [tr_eq] at ha
    rw [ha]
    exact isIntegral_intCast _
  rw [mul_left_comm]
  exact (isIntegral_natCast n).mul cleared

theorem cyclotomic_smul_mem_of_mem_sharpMod {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (F : IntermediateField ℚ K)
    {ι : Type} {X : Submodule (𝓞 F) (ι → F)} {x : ι → F} (hx : x ∈ sharpMod X) :
    (m : F) • x ∈ X := by
  refine sharpMod_induction (p := fun y => (m : F) • y ∈ X) (fun a ha y hy => ?_)
    (by simp) (fun y z hy hz => by rw [smul_add]; exact add_mem hy hz) hx
  rw [smul_smul]
  let b : 𝓞 F := ⟨(m : F) * a, cyclotomic_sharp_integral root F ha⟩
  exact X.smul_mem b hy

theorem degree_mul_normalizedTrace_integral (F : Type) [Field F] [NumberField F] (x : 𝓞 F) :
    IsIntegral ℤ ((finrank ℚ F : ℚ) * tr (x : F)) := by
  rw [tr_apply, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr finrank_pos.ne')]
  exact Algebra.isIntegral_trace x.2

theorem cyclotomic_integerCovol_le {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (F : IntermediateField ℚ K) : intCovol F ≤ (√(m : ℝ))^(finrank ℚ F) := by
  let n := finrank ℚ F
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_of_lt (finrank_pos : 0 < finrank ℚ F))
  have disc : |(discr F : ℝ)| ≤ (m : ℝ)^n := by
    have le := cyclotomic_subfield_discr_bound (K := K) (m := m) F
    exact_mod_cast (show |discr F| ≤ (m : ℤ)^n by
      rw [← Int.natCast_natAbs]
      exact_mod_cast le)
  change √(|(discr F : ℝ)| / (n : ℝ)^n) ≤ _
  apply (Real.sqrt_le_left (by positivity)).2
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ m)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ hn)).trans disc

set_option maxHeartbeats 1500000 in
/-- The widened auxiliary Gaussian has the same mass bound over every totally real subfield.
The normalized trace is cleared by the degree and the trace dual by the conductor. -/
theorem smoothStretchMass_le {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (F : IntermediateField ℚ K) [IsTotallyReal F]
    {ι : Type} [Fintype ι] [DecidableEq ι] {M : HermitianLattice F ι} [M.Full]
    {P q : Matrix ι ι F} {χ : ι → F}
    (pos : TotPos P) (nz : χ ≠ 0) {c d : ℚ} (hc : 0 ≤ c) (hd : 0 < d)
    (Kpos : TotPos (q+(c : F) • sqf χ))
    {H : Metric F ι} (hH : H.Over (q+(d : F) • sqf χ))
    (noLine : ∀ X : M.Saturated, moduleRank X.1 = 1 → H.degree X.1 ≤ 0)
    (trace : ∑ v : Place F, (((P.map v)⁻¹ * (q+(c : F) • sqf χ).map v).trace) ≤
      1 / (128 * ((finrank ℚ F * m^2 : ℕ) : ℝ)))
    {w : Place F → ℝ} (wpos : ∀ v, 0 < w v)
    (width : ∀ v : Place F, axisVal (P.map v) (atPlace v χ) +
      (primePowerShearVariance (finrank ℚ F*m^2) (finrank ℚ F) : ℝ) * (d : ℝ) / 2 ≤ (w v)^2) :
    (periodStretchMetric pos nz wpos).mass (sharpMod M.carrierModule) ≤ 3/2 := by
  have ht : 0 < finrank ℚ F := finrank_pos
  have epos : (0 : ℝ) < (finrank ℚ F * m^2 : ℕ) :=
    Nat.cast_pos.2 (Nat.mul_pos ht (pow_pos (NeZero.pos m) _))
  have scale : (m : ℝ)^2 ≤ (finrank ℚ F * m^2 : ℕ) := by
    push_cast
    exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast ht)
  exact periodStretchMass_le_of_scale epos (NeZero.pos m)
    (fun _ hx => cyclotomic_smul_mem_of_mem_sharpMod root F hx) scale
    pos nz hc hd Kpos hH noLine trace wpos (fun v => by
      simpa [primePowerShearVariance, Nat.cast_mul] using width v)

set_option maxHeartbeats 1600000 in
/-- The widened-metric trace and no-positive-line hypotheses imply the
first-moment estimate with the conductor and degree trace scale. -/
theorem smoothPlaneCount_le_of_covariance {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m)
    (F : IntermediateField ℚ K) [IsTotallyReal F]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : HermitianLattice F ι} [M.Full] {P q₀ : Matrix ι ι F} {χ : ι → F}
    (Ppos : TotPos P) (nz : χ ≠ 0) (mem : χ ∈ dualModule M.carrierModule)
    {c d : ℚ} (hc : 0 ≤ c) (hd : 0 < d)
    (Kpos : TotPos (q₀+(c : F) • sqf χ))
    {H : Metric F ι} (hH : H.Over (q₀+(d : F) • sqf χ))
    (noLine : ∀ X : M.Saturated, moduleRank X.1 = 1 → H.degree X.1 ≤ 0)
    (trace : ∑ v : Place F, (((P.map v)⁻¹ * (q₀+(c : F) • sqf χ).map v).trace) ≤
      1/(128*((finrank ℚ F*m^2 : ℕ) : ℝ)))
    {s₁ w₀ B : ℝ} (ps : ∀ _ : Place F, 0 < s₁) (hs₁ : 1 ≤ s₁)
    (wpos : 0 < w₀) (hB : 1 ≤ B)
    (q : RankTwo.Query F) (r_gt : 1 < q.r) (large : √(finrank ℚ F : ℝ)*(q.r : ℝ)*w₀ ≤ B)
    (width : ∀ v : Place F, axisVal (P.map v) (atPlace v χ) +
      (primePowerShearVariance (finrank ℚ F*m^2) (finrank ℚ F) : ℝ)*(d : ℝ)/2 ≤ w₀^2)
    {k : ℝ} (hk : 0 ≤ k) :
    let law := dualModLaw M.carrierModule (periodStretchMetric Ppos nz ps) 0
    let query (ξ : ι → F) : RankTwo.Query F := {q with t := ξ ⬝ᵥ axis P χ}
    law.prob {ξ | ∃ L : (query ξ).lat.Saturated, moduleRank L.1 = 1 ∧
      k ≤ (query ξ).lat.metric.degree L.1} ≤
      ((17/2)*(4*√(finrank ℚ F : ℝ))^2*(m : ℝ)*Real.exp (-2*k)*B)^(finrank ℚ F) := by
  refine periodPlaneCount_le_of_shifted_bound (NeZero.pos m) rfl
    (cyclotomic_integerCovol_le (m := m) F) (by positivity) ?_
    Ppos nz mem ps hs₁ wpos hB q r_gt large ?_ hk
  · intro s hs x
    simpa only [periodShearGamma, mul_assoc] using integerShiftedMass_le hs x
  · intro w wp wge
    exact smoothStretchMass_le root F Ppos nz hc hd Kpos hH noLine trace wp
      (fun v => (width v).trans (pow_le_pow_left₀ wpos.le (wge v) 2))

end PrimeFiltration
