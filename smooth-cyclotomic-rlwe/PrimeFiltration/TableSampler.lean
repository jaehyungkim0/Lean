import PrimeFiltration.PrimePowerSampler

namespace PrimeFiltration

open QL QL.Descent Matrix NumberField Module

variable {p t : ℕ} {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
    {M : HermitianLattice F ι}

theorem tableSharpGramIntegral
    (clearSharp : ∀ x ∈ sharpMod M.carrierModule, (p : F) • x ∈ M.carrierModule)
    (clearsTrace : ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F)))
    {φ : Matrix ι ι F} (integral : M.HasIntegralValues φ)
    {x y : ι → F} (hx : x ∈ sharpMod M.carrierModule) (hy : y ∈ sharpMod M.carrierModule) :
    IsIntegral ℤ (((t * p^2 : ℕ) : ℚ) * tr (x ⬝ᵥ φ *ᵥ y)) := by
  have value := integral _ (clearSharp x hx)
    _ (clearSharp y hy)
  let w : 𝓞 F := ⟨(p : F) • x ⬝ᵥ φ *ᵥ ((p : F) • y), value⟩
  have eq : (w : F) = ((p : ℚ)^2) • (x ⬝ᵥ φ *ᵥ y) := by
    change ((p : F) • x ⬝ᵥ φ *ᵥ ((p : F) • y)) = _
    rw [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    simp [Algebra.smul_def, pow_two, mul_assoc]
  have h := clearsTrace w
  rw [eq, map_smul, smul_eq_mul] at h
  simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using h

variable [IsTotallyReal F] [DecidableEq ι]

theorem valid_tableInstOn
    (hp : 0 < p) (clearSharp : ∀ x ∈ sharpMod M.carrierModule, (p : F) • x ∈ M.carrierModule)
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
      (tableSharpGramIntegral clearSharp clearsTrace integral (he.mem i) (he.mem j))
    change (((((d : ℚ) * trGram φ e i j).num : ℤ) : ℚ)) = (d : ℚ) * trGram φ e i j
    change (z : ℚ) = (d : ℚ) * trGram φ e i j at hz
    rw [← hz, Rat.num_intCast]
  have hbR : J.bR = (d : ℝ) • (trGram φ e).map (↑) := by
    ext i j
    have entry : ((J.b i j : ℤ) : ℚ) = (d : ℚ) * trGram φ e i j := congrFun₂ hb i j
    change ((J.b i j : ℤ) : ℝ) = (d : ℝ) * (trGram φ e i j : ℝ)
    exact_mod_cast entry
  have dpos : (0 : ℝ) < d := by exact_mod_cast Nat.mul_pos ht (pow_pos hp _)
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

end PrimeFiltration
