import PrimeFiltration.TraceDual
import QL.P01.Sampler.Integral

namespace PrimeFiltration
open QL Module NumberField Matrix

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}

/-- Multiplication by the conductor clears the normalized trace dual. -/
theorem periodSharpIntegral (hz : IsPrimitiveRoot ζ p) {a : F} (ha : a ∈ sharp F) :
    IsIntegral ℤ ((p : F)*a) := by
  apply clearIntermediateTraceDual hz
  intro y hy
  obtain ⟨m, h⟩ := (QL.mem_sharp.1 ha) y hy
  rw [tr_apply, div_eq_iff (Nat.cast_ne_zero.2 finrank_pos.ne')] at h
  rw [h]
  exact (isIntegral_intCast m).mul (isIntegral_natCast (finrank ℚ F))

private theorem normalized_of_sharp {a : F} (ha : a ∈ sharp F) : InNormalizedTraceDual F a := by
  intro y hy
  obtain ⟨m, h⟩ := QL.mem_sharp.1 ha y hy
  rw [← tr_apply, h]
  exact isIntegral_intCast m

variable {ι : Type} [Fintype ι]

/-- The scaled normalized trace Gram entry is an integer for all pairs
in the normalized trace dual times the original module. -/
theorem periodSharpGramIntegral (hz : IsPrimitiveRoot ζ p)
    {M : HermitianLattice F ι} {φ : Matrix ι ι F}
    (integral : M.HasIntegralValues φ) {x y : ι → F}
    (hx : x ∈ sharpMod M.carrierModule) (hy : y ∈ sharpMod M.carrierModule) :
    IsIntegral ℤ ((p : ℚ)^2 * tr (x ⬝ᵥ φ *ᵥ y)) := by
  refine sharpMod_induction (p := fun x => IsIntegral ℤ ((p : ℚ)^2 * tr (x ⬝ᵥ φ *ᵥ y)))
    (fun a ha x hx => ?_) (by simp [isIntegral_zero])
    (fun x₁ x₂ h₁ h₂ => by simpa only [add_dotProduct, map_add, mul_add] using h₁.add h₂) hx
  refine sharpMod_induction (p := fun y => IsIntegral ℤ ((p : ℚ)^2 * tr (a • x ⬝ᵥ φ *ᵥ y)))
    (fun b hb y hy => ?_) (by simp [isIntegral_zero])
    (fun y₁ y₂ h₁ h₂ => by simpa only [mulVec_add, dotProduct_add, map_add, mul_add] using h₁.add h₂) hy
  let u := x ⬝ᵥ φ *ᵥ y
  have uInt : IsIntegral ℤ u := integral x hx y hy
  have bu : b*u ∈ sharp F := by
    have elem := (sharp F : Submodule (𝓞 F) F).smul_mem (⟨u,uInt⟩ : 𝓞 F) hb
    change u*b ∈ sharp F at elem
    simpa only [mul_comm] using elem
  have h := normalizedDualGramIntegral hz F (normalized_of_sharp ha) (normalized_of_sharp bu)
  have bilinear : (a • x ⬝ᵥ φ *ᵥ b • y) = a*(b*u) := by
    simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, u]
    ring
  have expanded : ((p : ℚ)^2 * tr (a • x ⬝ᵥ φ *ᵥ b • y)) =
      (p : ℚ) * ((p : ℚ) * (Algebra.trace ℚ F (a*(b*u)) / finrank ℚ F)) := by
    rw [bilinear, tr_apply, pow_two, mul_assoc]
  rw [expanded]
  exact (isIntegral_natCast p).mul h

/-- The exact normalized-trace sampling instance with the prime conductor
scale in the integral Gram matrix. -/
noncomputable def periodInstOn {D : ℕ} (p : ℕ) (e : Fin D → ι → F)
    (φ S : Matrix ι ι F) (c : ι → F) (eighth : Bool) : SamplingInstance :=
  ⟨D, of fun i j => ((p : ℚ)^2 * trGram φ e i j).num, trGram S e, trVal c e, eighth⟩

variable [IsTotallyReal F] [DecidableEq ι]

/-- The prime-conductor integral sampler satisfies the same instance
interface, with a sufficient relative-trace bound. -/
theorem valid_periodInstOn (hz : IsPrimitiveRoot ζ p) {D : ℕ}
    {M : HermitianLattice F ι} [M.Full] {φ S : Matrix ι ι F}
    (integral : M.HasIntegralValues φ) (pos : TotPos φ) (width : TotPos S)
    (trace : ∑ v : Place F, ((S.map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*(p : ℝ)^2))
    {e : Fin D → ι → F} (he : IsZBasis (sharpMod M.carrierModule) e) (c : ι → F) (eighth : Bool) :
    let J := periodInstOn p e φ S c eighth
    J.Valid ∧ J.b.map (↑) = ((p : ℚ)^2) • trGram φ e ∧
      ((J.SR⁻¹ * J.bR).trace ≤ 1/2^6) := by
  let J := periodInstOn p e φ S c eighth
  have hb : J.b.map (↑) = ((p : ℚ)^2) • trGram φ e := by
    apply Matrix.ext
    intro j k
    obtain ⟨z,hz'⟩ := IsIntegrallyClosed.isIntegral_iff.1 (periodSharpGramIntegral hz integral (he.mem j) (he.mem k))
    change (( ((p : ℚ)^2 * trGram φ e j k).num : ℤ) : ℚ) = (p : ℚ)^2 * trGram φ e j k
    change (z : ℚ) = (p : ℚ)^2 * trGram φ e j k at hz'
    rw [← hz', Rat.num_intCast]
  have hbR : J.bR = ((p : ℝ)^2) • (trGram φ e).map (↑) := by
    apply Matrix.ext
    intro j k
    have entry : ((J.b j k : ℤ) : ℚ) = (p : ℚ)^2 * trGram φ e j k := congrFun₂ hb j k
    change ((J.b j k : ℤ) : ℝ) = (p : ℝ)^2 * (trGram φ e j k : ℝ)
    exact_mod_cast entry
  have ht : (J.SR⁻¹ * J.bR).trace ≤ 1/2^6 := by
    obtain ⟨B,hB⟩ := he.exists_basis
    rw [hbR]
    change (((trGram S e).map ((↑) : ℚ → ℝ))⁻¹ * ((p : ℝ)^2) •
      (trGram φ e).map ((↑) : ℚ → ℝ)).trace ≤ _
    rw [Matrix.mul_smul, trace_smul, trGram_map, trGram_map, ← funext₂ hB,
      trace_blockGram B width, smul_eq_mul]
    have ppos : 0 < (p : ℝ)^2 := by exact_mod_cast (sq_pos_of_pos (Fact.out : p.Prime).pos)
    apply (le_div_iff₀ ppos).1 ?_ |> fun h => (mul_comm ..).le.trans h
    simpa only [div_div] using trace
  have ppos : 0 < (p : ℝ)^2 := by exact_mod_cast (sq_pos_of_pos (Fact.out : p.Prime).pos)
  refine ⟨⟨hbR ▸ (he.posDef_trGram pos).smul ppos, he.posDef_trGram width, ht.trans ?_⟩, hb, ht⟩
  have eps_pos : (0 : ℝ) < J.eps := by linarith [J.le_eps]
  have log_pos : 0 < Real.log (2/J.eps) := Real.log_pos ((one_lt_div eps_pos).2 (by linarith [J.eps_le]))
  have log_le : Real.log (2/J.eps) ≤ Real.log 16 :=
    Real.log_le_log (by positivity) ((div_le_iff₀ eps_pos).2 (by linarith [J.le_eps]))
  have sixtyfour : (1 : ℝ)/2^6 ≤ 1/(4*Real.log 16) := by interval
  exact sixtyfour.trans (one_div_le_one_div_of_le (by positivity) (by linarith))

omit [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] in
/-- The returned integer coordinates decode to the required module
Gaussian. The altered integral first matrix leaves the law intact. -/
theorem periodInstOn_law {D : ℕ} {M : HermitianLattice F ι} [M.Full]
    {e : Fin D → ι → F} (he : IsZBasis (sharpMod M.carrierModule) e)
    (φ : Matrix ι ι F) {S : Matrix ι ι F} (pos : TotPos S) (c : ι → F) (eighth : Bool)
    (events : Set (ι → F)) :
    (periodInstOn p e φ S c eighth).law.prob {y | ofCoordsOn e y ∈ events} =
      (dualModLaw M.carrierModule (.ofE S pos) (fun v => atPlace v c)).prob {χ | (χ : ι → F) ∈ events} :=
  he.pr_law_instOn φ pos c eighth events

end PrimeFiltration
