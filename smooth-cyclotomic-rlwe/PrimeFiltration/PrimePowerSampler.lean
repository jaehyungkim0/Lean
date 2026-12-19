import PrimeFiltration.PrimePowerCovariance
import PrimeFiltration.PeriodGaussianInput
import PrimeFiltration.PeriodImprovementVanish

namespace PrimeFiltration

open QL QL.Descent Matrix NumberField Module

variable {p a t : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} {ι : Type} [Fintype ι]
    {M : HermitianLattice F ι}

/-- The sampler uses the integer form obtained by clearing the two
trace-dual arguments with the base prime and the resulting trace with
the period trace denominator. -/
theorem primePowerSharpGramIntegral (odd : p ≠ 2)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (clearsTrace : ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F)))
    {φ : Matrix ι ι F} (integral : M.HasIntegralValues φ)
    {x y : ι → F} (hx : x ∈ sharpMod M.carrierModule) (hy : y ∈ sharpMod M.carrierModule) :
    IsIntegral ℤ (((t * p^2 : ℕ) : ℚ) * tr (x ⬝ᵥ φ *ᵥ y)) := by
  have value := integral _ (primePowerSmul_mem_of_mem_sharpMod odd root F hx)
    _ (primePowerSmul_mem_of_mem_sharpMod odd root F hy)
  let w : 𝓞 F := ⟨(p : F) • x ⬝ᵥ φ *ᵥ ((p : F) • y), value⟩
  have eq : (w : F) = ((p : ℚ)^2) • (x ⬝ᵥ φ *ᵥ y) := by
    change ((p : F) • x ⬝ᵥ φ *ᵥ ((p : F) • y)) = _
    rw [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp [Algebra.smul_def, pow_two, mul_assoc]
  have h := clearsTrace w
  rw [eq, map_smul, smul_eq_mul] at h
  simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using h

/-- Exact sample instance at the prime-power trace scale. -/
noncomputable def primePowerInstOn {L : Type} [Field L] [NumberField L] {D : ℕ}
    (scale : ℕ) (e : Fin D → ι → L) (φ S : Matrix ι ι L)
    (c : ι → L) (eighth : Bool) : SamplingInstance :=
  ⟨D, of fun i j => ((scale : ℚ) * trGram φ e i j).num, trGram S e, trVal c e, eighth⟩

variable [IsTotallyReal F] [DecidableEq ι]

/-- The rescaled semantic sample instance satisfies the quantum
sampler interface, including the relative trace requirement. -/
theorem valid_primePowerInstOn (odd : p ≠ 2) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (ht : 0 < t) (clearsTrace : ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F)))
    {D : ℕ} [M.Full] {φ S : Matrix ι ι F}
    (integral : M.HasIntegralValues φ) (pos : TotPos φ) (width : TotPos S)
    (trace : ∑ v : Place F, ((S.map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*((t*p^2 : ℕ) : ℝ)))
    {e : Fin D → ι → F} (he : IsZBasis (sharpMod M.carrierModule) e)
    (c : ι → F) (eighth : Bool) :
    let J := primePowerInstOn (t*p^2) e φ S c eighth
    J.Valid ∧ J.b.map (↑) = ((t*p^2 : ℕ) : ℚ) • trGram φ e ∧
      ((J.SR⁻¹ * J.bR).trace ≤ 1/2^6) := by
  let d := t*p^2
  let J := primePowerInstOn d e φ S c eighth
  have hb : J.b.map (↑) = (d : ℚ) • trGram φ e := by
    ext i j
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (primePowerSharpGramIntegral odd root clearsTrace integral (he.mem i) (he.mem j))
    change (((((d : ℚ) * trGram φ e i j).num : ℤ) : ℚ)) = (d : ℚ) * trGram φ e i j
    change (z : ℚ) = (d : ℚ) * trGram φ e i j at hz
    rw [← hz, Rat.num_intCast]
  have hbR : J.bR = (d : ℝ) • (trGram φ e).map (↑) := by
    ext i j
    have entry : ((J.b i j : ℤ) : ℚ) = (d : ℚ) * trGram φ e i j := congrFun₂ hb i j
    change ((J.b i j : ℤ) : ℝ) = (d : ℝ) * (trGram φ e i j : ℝ)
    exact_mod_cast entry
  have dpos : (0 : ℝ) < d := by exact_mod_cast Nat.mul_pos ht (pow_pos hp.out.pos _)
  have trBound : (J.SR⁻¹ * J.bR).trace ≤ 1/2^6 := by
    obtain ⟨B, hB⟩ := he.exists_basis
    rw [hbR]
    change (((trGram S e).map ((↑) : ℚ → ℝ))⁻¹ * (d : ℝ) •
      (trGram φ e).map ((↑) : ℚ → ℝ)).trace ≤ _
    rw [Matrix.mul_smul, trace_smul, trGram_map, trGram_map, ← funext₂ hB,
      trace_blockGram B width, smul_eq_mul, mul_comm]
    exact (le_div_iff₀ dpos).mp (by simpa only [div_div] using trace)
  refine ⟨⟨hbR ▸ (he.posDef_trGram pos).smul dpos, he.posDef_trGram width, trBound.trans ?_⟩,
    hb, trBound⟩
  have eps_pos : (0 : ℝ) < J.eps := by linarith [J.le_eps]
  have log_pos : 0 < Real.log (2/J.eps) := Real.log_pos ((one_lt_div eps_pos).2 (by linarith [J.eps_le]))
  have log_le : Real.log (2/J.eps) ≤ Real.log 16 :=
    Real.log_le_log (by positivity) ((div_le_iff₀ eps_pos).2 (by linarith [J.le_eps]))
  have sixtyfour : (1 : ℝ)/2^6 ≤ 1/(4*Real.log 16) := by interval
  exact sixtyfour.trans (one_div_le_one_div_of_le (by positivity) (by linarith))

omit [Fact p.Prime] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] in
/-- The rescaled integral matrix leaves the decoded Gaussian law intact. -/
theorem primePowerInstOn_law {D : ℕ} [M.Full]
    {e : Fin D → ι → F} (he : IsZBasis (sharpMod M.carrierModule) e)
    (scale : ℕ) (φ : Matrix ι ι F) {S : Matrix ι ι F} (pos : TotPos S)
    (c : ι → F) (eighth : Bool) (events : Set (ι → F)) :
    (primePowerInstOn scale e φ S c eighth).law.prob {y | ofCoordsOn e y ∈ events} =
      (dualModLaw M.carrierModule (.ofE S pos) (fun v => atPlace v c)).prob {χ | (χ : ι → F) ∈ events} :=
  he.pr_law_instOn φ pos c eighth events

theorem primePowerInstOn_vanish (odd : p ≠ 2) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (ht : 0 < t) (clearsTrace : ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F))) {D : ℕ}
    [M.Full] {φ S : Matrix ι ι F}
    (integral : M.HasIntegralValues φ) (pos : TotPos φ) (width : TotPos S)
    (trace : ∑ v : Place F, ((S.map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*((t*p^2 : ℕ) : ℝ)))
    {e : Fin D → ι → F} (he : IsZBasis (sharpMod M.carrierModule) e) (eighth : Bool)
    {x : ι → F} (hx : x ≠ 0) :
    (primePowerInstOn (t*p^2) e φ S 0 eighth).law.prob {y | ofCoordsOn e y ⬝ᵥ x = 0} ≤ 3/4 := by
  let a : ℚ := ((t*p^2 : ℕ) : ℚ)
  let ψ : Matrix ι ι F := (a : F) • φ
  have ap : (0 : ℝ) < ((t*p^2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos ht (pow_pos hp.out.pos _)
  have ψPos : TotPos ψ := by
    intro v
    change (((a : F) • φ).map v).PosDef
    rw [Matrix.map_smul_ringHom, map_ratCast]
    exact (pos v).smul (by dsimp [a]; exact_mod_cast ap)
  let H := Metric.ofE ψ ψPos
  let W := Metric.ofE S width
  have hH : ∀ y ∈ sharpMod M.carrierModule, y ≠ 0 → 1 ≤ 4*H.inner y y := by
    intro y hy ne
    obtain ⟨z, eq⟩ := IsIntegrallyClosed.isIntegral_iff.1 (primePowerSharpGramIntegral odd root clearsTrace integral hy hy)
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
  rw [primePowerInstOn_law he (t*p^2) φ width 0 eighth A]
  have target : (dualModLaw M.carrierModule W 0).prob {w | tr ((w : ι → F) ⬝ᵥ x) = 0} ≤ 3/4 :=
    dualModLaw_vanish hH htrace hx
  simp only [map_zero]
  refine (PMF.pr_mono _ fun w h => ?_).trans target
  change (w : ι → F) ⬝ᵥ x = 0 at h
  exact (congrArg tr h).trans (map_zero _)

end PrimeFiltration
