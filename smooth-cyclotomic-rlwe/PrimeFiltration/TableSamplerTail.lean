import PrimeFiltration.PeriodImprovementTail
import PrimeFiltration.TableSampler

namespace PrimeFiltration

open QL QL.Descent Matrix Module NumberField OneField ProbabilityTheory Finset
open scoped MatrixOrder

variable {p t : ℕ} {F : Type} [Field F] [NumberField F]
    {ι : Type} [Fintype ι] [DecidableEq ι] [IsTotallyReal F]

/-- Conductor-scaled integrality and the relative trace bound give the
mass hypothesis needed for the generic Gaussian tail lemma. -/
theorem tableSharpMass_le (hp : 0 < p)
    {M : HermitianLattice F ι} [M.Full]
    (clearSharp : ∀ x ∈ sharpMod M.carrierModule, (p : F) • x ∈ M.carrierModule)
    (ht : 0 < t) (clears : ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F)))
    {φ S : Matrix ι ι F}
    (integral : M.HasIntegralValues φ) (pos : TotPos φ) (width : TotPos S)
    (trace : ∑ v : Place F, ((S.map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*((t*p^2 : ℕ) : ℝ))) :
    (Metric.ofE S width).mass (sharpMod M.carrierModule) - 1 ≤ 1/100 := by
  let scale : ℚ := (t*p^2 : ℕ)
  let ψ : Matrix ι ι F := (scale : F) • φ
  have ap : (0 : ℝ) < ((t*p^2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos ht (pow_pos hp _))
  have ψPos : TotPos ψ := by
    intro v
    change (((scale : F) • φ).map v).PosDef
    rw [Matrix.map_smul_ringHom, map_ratCast]
    exact (pos v).smul (by dsimp [scale]; exact_mod_cast ap)
  let H := Metric.ofE ψ ψPos
  apply mass_sharpMod_sub_one_le (H := H) ?_ ?_
  · intro y hy ne
    obtain ⟨z, zEq⟩ := IsIntegrallyClosed.isIntegral_iff.1 (tableSharpGramIntegral clearSharp clears integral hy hy)
    have eval : H.inner y y = (z : ℝ) := by
      rw [show H = Metric.ofE ψ ψPos from rfl, (Metric.over_ofE ψ ψPos).inner_eq]
      change (tr (y ⬝ᵥ ((scale : F) • φ) *ᵥ y) : ℝ) = z
      rw [smul_mulVec, dotProduct_smul, Rat.cast_smul_eq_qsmul, map_smul, smul_eq_mul]
      exact_mod_cast zEq.symm
    have positive : (0 : ℝ) < (z : ℝ) := eval ▸ mean_pos fun v => Metric.squaredNormAt_pos _ v ne
    have low : (1 : ℤ) ≤ z := by
      have posz : (0 : ℤ) < z := by exact_mod_cast positive
      omega
    rw [eval]
    exact (by exact_mod_cast low : (1 : ℝ) ≤ z).trans (le_mul_of_one_le_left positive.le (by norm_num))
  · have entries (v : Place F) : ((S.map v)⁻¹ * H.gram v).trace =
        ((t*p^2 : ℕ) : ℝ) * ((S.map v)⁻¹ * φ.map v).trace := by
      change ((S.map v)⁻¹ * (((scale : F) • φ).map v)).trace = _
      rw [Matrix.map_smul_ringHom, map_ratCast, Matrix.mul_smul, trace_smul, smul_eq_mul]
      simp only [scale, Rat.cast_natCast]
    simp only [Metric.ofE, Metric.ofReal]
    rw [Finset.sum_congr rfl (fun v _ => entries v), ← Finset.mul_sum]
    exact (mul_comm ..).le.trans ((le_div_iff₀ ap).1 (by simpa only [div_div] using trace))

set_option maxHeartbeats 1600000 in
/-- The rescaled sampling instance gives the local tail estimate after decoding. -/
theorem tableInstOn_tail (hp : 0 < p)
    {M : HermitianLattice F ι} [M.Full]
    (clearSharp : ∀ x ∈ sharpMod M.carrierModule, (p : F) • x ∈ M.carrierModule)
    (ht : 0 < t) (clears : ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F))) {D : ℕ}
    {φ S : Matrix ι ι F}
    (integral : M.HasIntegralValues φ) (pos : TotPos φ) (width : TotPos S)
    (trace : ∑ v : Place F, ((S.map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*((t*p^2 : ℕ) : ℝ)))
    {e : Fin D → ι → F} (he : IsZBasis (sharpMod M.carrierModule) e)
    (c : ι → F) (eighth : Bool) (v : Place F) (z : ι → ℂ) {x : ℝ} (hx : 1 ≤ x) :
    (primePowerInstOn (t*p^2) e φ S c eighth).law.prob {y |
      ¬ ‖complexValue (atPlace v (ofCoordsOn e y - c)) z‖^2 ≤
        x * finrank ℚ F * hermitianProduct (S.map v) z} ≤ 5 * Real.exp (-x) := by
  let events : Set (ι → F) := {w |
    ¬ ‖complexValue (atPlace v (w - c)) z‖^2 ≤ x * finrank ℚ F * hermitianProduct (S.map v) z}
  change (primePowerInstOn (t*p^2) e φ S c eighth).law.prob {y | ofCoordsOn e y ∈ events} ≤ _
  have law : (primePowerInstOn (t*p^2) e φ S c eighth).law.prob {y | ofCoordsOn e y ∈ events} =
      (dualModLaw M.carrierModule (.ofE S width) (fun v => atPlace v c)).prob {w | (w : ι → F) ∈ events} :=
    he.pr_law_instOn φ width c eighth events
  refine law.le.trans ?_
  have mass := tableSharpMass_le hp clearSharp ht clears integral pos width trace
  simpa only [events, Set.mem_ofPred_eq, map_sub, Metric.ofE, Metric.ofReal] using
    dualModLaw_tail_of_mass mass (fun v => atPlace v c) v z hx

variable {M : HermitianLattice F ι} {p t : ℕ}

theorem tableInstOn_vanish (p0 : 0 < p)
    (clearSharp : ∀ y ∈ sharpMod M.carrierModule, (p : F) • y ∈ M.carrierModule)
    (ht : 0 < t) (clearsTrace : ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F))) {D : ℕ}
    [M.Full] {φ S : Matrix ι ι F}
    (integral : M.HasIntegralValues φ) (pos : TotPos φ) (width : TotPos S)
    (trace : ∑ v : Place F, ((S.map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*((t*p^2 : ℕ) : ℝ)))
    {e : Fin D → ι → F} (he : IsZBasis (sharpMod M.carrierModule) e) (eighth : Bool)
    {x : ι → F} (hx : x ≠ 0) :
    (primePowerInstOn (t*p^2) e φ S 0 eighth).law.prob {y | ofCoordsOn e y ⬝ᵥ x = 0} ≤ 3/4 := by
  let a : ℚ := ((t*p^2 : ℕ) : ℚ)
  let ψ : Matrix ι ι F := (a : F) • φ
  have ap : (0 : ℝ) < ((t*p^2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos ht (pow_pos p0 _)
  have ψPos : TotPos ψ := by
    intro v
    change (((a : F) • φ).map v).PosDef
    rw [Matrix.map_smul_ringHom, map_ratCast]
    exact (pos v).smul (by dsimp [a]; exact_mod_cast ap)
  let H := Metric.ofE ψ ψPos
  let W := Metric.ofE S width
  have hH : ∀ y ∈ sharpMod M.carrierModule, y ≠ 0 → 1 ≤ 4*H.inner y y := by
    intro y hy ne
    obtain ⟨z, eq⟩ := IsIntegrallyClosed.isIntegral_iff.1 (tableSharpGramIntegral clearSharp clearsTrace integral hy hy)
    have val : H.inner y y = (z : ℝ) := by
      rw [show H = Metric.ofE ψ ψPos from rfl, (Metric.over_ofE ψ ψPos).inner_eq]
      change (tr (y ⬝ᵥ ((a : F) • φ) *ᵥ y) : ℝ) = z
      rw [smul_mulVec, dotProduct_smul, Rat.cast_smul_eq_qsmul, map_smul, smul_eq_mul]
      exact_mod_cast eq.symm
    have positive : (0 : ℝ) < (z : ℝ) := val ▸ mean_pos fun v => Metric.squaredNormAt_pos _ v ne
    have low : (1 : ℤ) ≤ z := by
      have posz : (0 : ℤ) < z := by exact_mod_cast positive
      omega
    rw [val]
    exact (by exact_mod_cast low : (1 : ℝ) ≤ z).trans (le_mul_of_one_le_left positive.le (by norm_num))
  have htrace : ∑ v, ((W.gram v)⁻¹ * H.gram v).trace ≤ 1/2^6 := by
    have entries (v : Place F) : ((S.map v)⁻¹ * H.gram v).trace =
        ((t*p^2 : ℕ) : ℝ) * ((S.map v)⁻¹ * φ.map v).trace := by
      change ((S.map v)⁻¹ * (((a : F) • φ).map v)).trace = _
      rw [Matrix.map_smul_ringHom, map_ratCast, Matrix.mul_smul, trace_smul, smul_eq_mul]
      simp only [a, Rat.cast_natCast]
    simp only [W, Metric.ofE, Metric.ofReal]
    rw [Finset.sum_congr rfl (fun v _ => entries v), ← Finset.mul_sum]
    exact (mul_comm ..).le.trans ((le_div_iff₀ ap).1 (by simpa only [div_div] using trace))
  let A : Set (ι → F) := {w | w ⬝ᵥ x = 0}
  change (primePowerInstOn (t*p^2) e φ S 0 eighth).law.prob {y | ofCoordsOn e y ∈ A} ≤ _
  have law : (primePowerInstOn (t*p^2) e φ S 0 eighth).law.prob {y | ofCoordsOn e y ∈ A} =
      (dualModLaw M.carrierModule (.ofE S width) (fun v => atPlace v (0 : ι → F))).prob {w | (w : ι → F) ∈ A} :=
    he.pr_law_instOn φ width 0 eighth A
  refine law.le.trans ?_
  have center : (fun v : Place F => atPlace v (0 : ι → F)) = 0 := funext fun v => map_zero _
  rw [center]
  have target : (dualModLaw M.carrierModule W 0).prob {w | tr ((w : ι → F) ⬝ᵥ x) = 0} ≤ 3/4 :=
    dualModLaw_vanish hH htrace hx
  refine (PMF.pr_mono _ fun w h => ?_).trans target
  change (w : ι → F) ⬝ᵥ x = 0 at h
  exact (congrArg tr h).trans (map_zero _)

end PrimeFiltration
