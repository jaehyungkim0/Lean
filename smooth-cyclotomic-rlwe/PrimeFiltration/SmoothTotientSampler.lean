import PrimeFiltration.TableSampler
import PrimeFiltration.SmoothTotientFirstMoment
import PrimeFiltration.PrimePowerSamplerWrite

namespace PrimeFiltration

open QL QL.Descent Matrix NumberField Module

/-- The computed shear query is a valid integral Gaussian sampler instance
over any totally real cyclotomic subfield. -/
theorem smoothWrittenShearSampler_valid {m n D r : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m)
    {F : IntermediateField ℚ K} [IsTotallyReal F] {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    {M : NLat F (Fin r)} [M.toHermitianLattice.Full]
    (E : Fin D → Fin r → Fin n → ℚ)
    (he : IsZBasis (sharpMod M.carrierModule) (fun j u => θ.equivFun.symm (E j u)))
    (q G : Matrix (Fin r) (Fin r) F) (χ : Fin r → F)
    (χ_ne : χ ≠ 0) (hχ : χ ∈ dualModule M.carrierModule)
    {c b : ℚ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (integral : M.HasIntegralValues q)
    (pos : TotPos (q + (c : F) • sqf χ))
    (traceCond : M.TraceCond (fun v => (q + (c : F) • sqf χ).map v) G b)
    (a S : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (center : Fin r → Fin n → ℚ)
    (eighth : Bool) :
    let d := finrank ℚ F*m^2
    (∀ v : Place F, axisVal ((primePowerShearBase d G).map v) (atPlace v χ) ≤
      (primePowerShearVariance d (finrank ℚ F) : ℝ)) →
    a.map θ.equivFun.symm = q + sqf χ →
    S.map θ.equivFun.symm = primePowerShearWidth d G χ →
    (primePowerLatticeSampler d T E a S center eighth).Valid := by
  intro d axis ha hs
  have degree : 0 < finrank ℚ F := finrank_pos
  have dp : 0 < d := Nat.mul_pos degree (pow_pos (NeZero.pos m) _)
  obtain ⟨integ, phiPos, width, trace⟩ := primePowerShearWidth_valid (S := M) dp hc₀ hc₁ χ_ne
    integral hχ pos traceCond axis
  rw [primePowerLatticeSampler_eq hT, ha, hs]
  have dpR : (0 : ℝ) < d := by exact_mod_cast dp
  have bound : ∑ v : Place F,
      (((primePowerShearWidth d G χ).map v)⁻¹ * (q + sqf χ).map v).trace ≤
        1/(2^6*(d : ℝ)) := by
    exact trace.trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith)
  exact (valid_tableInstOn (NeZero.pos m) (fun _ hx => cyclotomic_smul_mem_of_mem_sharpMod root F hx)
    degree (degree_mul_normalizedTrace_integral F) integ phiPos width bound he
    (fun i => θ.equivFun.symm (center i)) eighth).1

end PrimeFiltration
