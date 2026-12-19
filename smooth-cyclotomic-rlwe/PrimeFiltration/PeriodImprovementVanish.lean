import PrimeFiltration.PeriodImprovementTail

namespace PrimeFiltration.OneField

open QL QL.Descent Matrix NumberField Module Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    [IsTotallyReal E] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The prime-conductor Gaussian has the vanishing bound of the integral
sampler. The bound holds for every fixed nonzero field vector. -/
theorem periodInstOn_vanish (hz : IsPrimitiveRoot ζ p) {D : ℕ}
    {M : HermitianLattice E ι} [M.Full] {φ S : Matrix ι ι E}
    (integral : M.HasIntegralValues φ) (pos : TotPos φ) (width : TotPos S)
    (trace : ∑ v : Place E, ((S.map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*(p : ℝ)^2))
    {e : Fin D → ι → E} (he : IsZBasis (sharpMod M.carrierModule) e) (eighth : Bool)
    {x : ι → E} (hx : x ≠ 0) :
    (periodInstOn p e φ S 0 eighth).law.prob {y | ofCoordsOn e y ⬝ᵥ x = 0} ≤ 3/4 := by
  let a : ℚ := (p : ℚ)^2
  let ψ : Matrix ι ι E := (a : E) • φ
  have ap : (0 : ℝ) < (p : ℝ)^2 := by exact_mod_cast (sq_pos_of_pos (Fact.out : p.Prime).pos)
  have ψPos : TotPos ψ := by
    intro v
    change (((a : E) • φ).map v).PosDef
    rw [Matrix.map_smul_ringHom, map_ratCast]
    exact (pos v).smul (by dsimp [a]; exact_mod_cast ap)
  let H := Metric.ofE ψ ψPos
  let W := Metric.ofE S width
  have hH : ∀ y ∈ sharpMod M.carrierModule, y ≠ 0 → 1 ≤ 4*H.inner y y := by
    intro y hy ne
    obtain ⟨z, eq⟩ := IsIntegrallyClosed.isIntegral_iff.1 (periodSharpGramIntegral hz integral hy hy)
    have val : H.inner y y = (z : ℝ) := by
      rw [show H = Metric.ofE ψ ψPos from rfl, (Metric.over_ofE ψ ψPos).inner_eq]
      change (tr (y ⬝ᵥ ((a : E) • φ) *ᵥ y) : ℝ) = z
      rw [smul_mulVec, dotProduct_smul, Rat.cast_smul_eq_qsmul, map_smul, smul_eq_mul]
      exact_mod_cast eq.symm
    have positive : (0 : ℝ) < (z : ℝ) := val ▸ mean_pos fun v => Metric.squaredNormAt_pos _ v ne
    have low : (1 : ℤ) ≤ z := by
      have posz : (0 : ℤ) < z := by exact_mod_cast positive
      omega
    rw [val]
    exact (by exact_mod_cast low : (1 : ℝ) ≤ z).trans (le_mul_of_one_le_left positive.le (by norm_num))
  have htrace : ∑ v, ((W.gram v)⁻¹ * H.gram v).trace ≤ 1/2^6 := by
    have entries (v : Place E) : ((S.map v)⁻¹ * H.gram v).trace =
        (p : ℝ)^2 * ((S.map v)⁻¹ * φ.map v).trace := by
      change ((S.map v)⁻¹ * (((a : E) • φ).map v)).trace = _
      rw [Matrix.map_smul_ringHom, map_ratCast, Matrix.mul_smul, trace_smul, smul_eq_mul]
      simp only [a, Rat.cast_pow, Rat.cast_natCast]
    simp only [W, Metric.ofE, Metric.ofReal]
    rw [Finset.sum_congr rfl (fun v _ => entries v), ← Finset.mul_sum]
    exact (mul_comm ..).le.trans ((le_div_iff₀ ap).1 (by simpa only [div_div] using trace))
  let A : Set (ι → E) := {w | w ⬝ᵥ x = 0}
  change (periodInstOn p e φ S 0 eighth).law.prob {y | ofCoordsOn e y ∈ A} ≤ _
  rw [periodInstOn_law he φ width 0 eighth A]
  have target : (dualModLaw M.carrierModule W 0).prob {w | tr ((w : ι → E) ⬝ᵥ x) = 0} ≤ 3/4 :=
    dualModLaw_vanish hH htrace hx
  simp only [map_zero]
  refine (PMF.pr_mono _ fun w h => ?_).trans target
  change (w : ι → E) ⬝ᵥ x = 0 at h
  exact (congrArg tr h).trans (map_zero _)

end PrimeFiltration.OneField
