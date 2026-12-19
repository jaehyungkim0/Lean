import PrimeFiltration.PeriodGaussianInput

namespace PrimeFiltration
open QL Module NumberField Matrix ProbabilityTheory Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {ι : Type} [Fintype ι] [DecidableEq ι] [IsTotallyReal F]

/-- Conductor-scaled integrality and the relative trace bound give the
mass hypothesis needed for the generic Gaussian tail lemma. -/
theorem periodSharpMass_le (hz : IsPrimitiveRoot ζ p)
    {M : HermitianLattice F ι} [M.Full] {φ S : Matrix ι ι F}
    (integral : M.HasIntegralValues φ) (pos : TotPos φ) (width : TotPos S)
    (trace : ∑ v : Place F, ((S.map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*(p : ℝ)^2)) :
    (Metric.ofE S width).mass (sharpMod M.carrierModule) - 1 ≤ 1/100 := by
  let a : ℚ := (p : ℚ)^2
  let ψ : Matrix ι ι F := (a : F) • φ
  have ap : (0 : ℝ) < (p : ℝ)^2 := by exact_mod_cast (sq_pos_of_pos (Fact.out : p.Prime).pos)
  have ψPos : TotPos ψ := by
    intro v
    change (((a : F) • φ).map v).PosDef
    rw [Matrix.map_smul_ringHom, map_ratCast]
    exact (pos v).smul (by dsimp [a]; exact_mod_cast ap)
  let H := Metric.ofE ψ ψPos
  apply mass_sharpMod_sub_one_le (H := H) ?_ ?_
  · intro y hy ne
    obtain ⟨z, zEq⟩ := IsIntegrallyClosed.isIntegral_iff.1 (periodSharpGramIntegral hz integral hy hy)
    have eval : H.inner y y = (z : ℝ) := by
      rw [show H = Metric.ofE ψ ψPos from rfl, (Metric.over_ofE ψ ψPos).inner_eq]
      change (tr (y ⬝ᵥ ((a : F) • φ) *ᵥ y) : ℝ) = z
      rw [smul_mulVec, dotProduct_smul, Rat.cast_smul_eq_qsmul, map_smul, smul_eq_mul]
      exact_mod_cast zEq.symm
    have positive : (0 : ℝ) < (z : ℝ) := eval ▸ mean_pos fun v => Metric.squaredNormAt_pos _ v ne
    have low : (1 : ℤ) ≤ z := by
      have posz : (0 : ℤ) < z := by exact_mod_cast positive
      omega
    rw [eval]
    exact (by exact_mod_cast low : (1 : ℝ) ≤ z).trans (le_mul_of_one_le_left positive.le (by norm_num))
  · have entries (v : Place F) : ((S.map v)⁻¹ * H.gram v).trace =
        (p : ℝ)^2 * ((S.map v)⁻¹ * φ.map v).trace := by
      change ((S.map v)⁻¹ * (((a : F) • φ).map v)).trace = _
      rw [Matrix.map_smul_ringHom, map_ratCast, Matrix.mul_smul, trace_smul, smul_eq_mul]
      simp only [a, Rat.cast_pow, Rat.cast_natCast]
    simp only [Metric.ofE, Metric.ofReal]
    rw [Finset.sum_congr rfl (fun v _ => entries v), ← Finset.mul_sum]
    exact (mul_comm ..).le.trans ((le_div_iff₀ ap).1 (by simpa only [div_div] using trace))

/-- The prime-conductor sampling instance gives the local tail estimate
after decoding its integer output. -/
theorem periodInstOn_tail (hz : IsPrimitiveRoot ζ p) {D : ℕ}
    {M : HermitianLattice F ι} [M.Full] {φ S : Matrix ι ι F}
    (integral : M.HasIntegralValues φ) (pos : TotPos φ) (width : TotPos S)
    (trace : ∑ v : Place F, ((S.map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*(p : ℝ)^2))
    {e : Fin D → ι → F} (he : IsZBasis (sharpMod M.carrierModule) e)
    (c : ι → F) (eighth : Bool) (v : Place F) (z : ι → ℂ) {x : ℝ} (hx : 1 ≤ x) :
    (periodInstOn p e φ S c eighth).law.prob {y |
      ¬ ‖complexValue (atPlace v (ofCoordsOn e y - c)) z‖^2 ≤
        x * finrank ℚ F * hermitianProduct (S.map v) z} ≤ 5 * Real.exp (-x) := by
  let events : Set (ι → F) := {w |
    ¬ ‖complexValue (atPlace v (w - c)) z‖^2 ≤ x * finrank ℚ F * hermitianProduct (S.map v) z}
  change (periodInstOn p e φ S c eighth).law.prob {y | ofCoordsOn e y ∈ events} ≤ _
  rw [periodInstOn_law he φ width c eighth events]
  have mass := periodSharpMass_le (M := M) hz integral pos width trace
  simpa only [events, Set.mem_ofPred_eq, map_sub, Metric.ofE, Metric.ofReal] using
    dualModLaw_tail_of_mass mass (fun v => atPlace v c) v z hx

end PrimeFiltration
