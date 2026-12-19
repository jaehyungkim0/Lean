import PrimeFiltration.PeriodImprovementArbitraryWidth
import PrimeFiltration.PeriodImprovementReductionSpec
import PrimeFiltration.PeriodShiftedMassField
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

namespace PrimeFiltration.OneField

open QL QL.Descent Matrix NumberField Module Real
open scoped ENNReal

section General

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : HermitianLattice E ι} [M.Full] {P : Matrix ι ι E} {χ : ι → E}

noncomputable def periodShearGamma {F : Type} [Field F] [NumberField F] (w x : Place F → ℝ) : ℝ :=
  exp (-π * mean fun v => x v^2/(w v)^2)

private theorem periodShearCosetNorm {c : 𝓞 E} (h0 : (c : E) ≠ 0) {F : E → ℝ≥0∞} {B : ℝ≥0∞}
    (h : ∀ w, ∑' y : 𝓞 E, F (w + y) ≤ B) :
    ∑' z : 𝓞 E, F (z / c) ≤ ENNReal.ofReal (∏ v : Place E, |v c|) * B := by
  have := Ideal.finiteQuotientOfFreeOfNeBot (Ideal.span {c}) (by simpa using h0)
  have := Fintype.ofFinite (𝓞 E ⧸ Ideal.span {c})
  have hs : Function.Surjective fun p : (𝓞 E ⧸ Ideal.span {c}) × 𝓞 E => p.1.out + p.2 * c := fun z => by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1
      (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk (Ideal.span {c}) z)).symm)
    exact ⟨(_, y), (congrArg _ hy).trans (add_sub_cancel ..)⟩
  have hN : ∏ v : Place E, |v c| = Fintype.card (𝓞 E ⧸ Ideal.span {c}) := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton,
      ← Finset.abs_prod, ← norm_eq_prod, Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, Algebra.coe_norm_int]
  refine (ENNReal.tsum_le_tsum_comp_of_surjective hs _).trans ?_
  rw [ENNReal.tsum_prod', tsum_fintype, hN, ENNReal.ofReal_natCast, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun q _ => le_of_eq_of_le (tsum_congr fun y => ?_) (h ((q.out : 𝓞 E) / c))
  simp only [map_add, map_mul, add_div, mul_div_cancel_right₀ _ h0]

variable (positive : TotPos P) (nz : χ ≠ 0) {w : Place E → ℝ} (pw : ∀ v, 0 < w v)

omit [IsTotallyReal E] in
private theorem periodShearExpDual (ξ : ι → E) (y b : E) :
    exp (-π*(periodStretchMetric positive nz pw).dualSq (fun v => v b • atPlace v χ) (ξ+y • χ)) =
      periodShearGamma w (fun v => v (ξ ⬝ᵥ axis P χ)+v y-v b) *
        exp (-π*mean fun v => quad (P.map v)⁻¹ (circ (P.map v) (atPlace v χ) (atPlace v ξ))) := by
  rw [periodShearGamma, ← exp_add, ← mul_add, ← mean_add, Metric.dualSq]
  congr 3 with v
  have placeNz := mt (atPlace_eq_zero v).1 nz
  have hu : atPlace v (axis P χ) = axis (P.map v) (atPlace v χ) := comp_axis v P χ
  rw [map_add, map_smulₛₗ, add_sub_assoc, ← sub_smul, quad_apply, periodStretchMetric, Metric.ofReal,
    quad_stretch_inv (positive v) placeNz (pow_pos (pw v) 2), Descent.circ_add_smul (positive v) placeNz,
    add_dotProduct, smul_dotProduct, dot_axis (positive v) placeNz, map_dotProduct, hu, smul_eq_mul,
    mul_one, add_sub_assoc, quad_apply]

omit [IsTotallyReal E] in
private theorem periodStretchDet :
    ∏ v, √((periodStretchMetric positive nz pw).gram v).det =
      (∏ v : Place E, √((P.map v).det / axisVal (P.map v) (atPlace v χ))) * ∏ v, w v := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [periodStretchMetric, Metric.ofReal, det_stretch (positive v) (mt (atPlace_eq_zero v).1 nz),
    mul_div_left_comm, mul_comm, sqrt_mul' _ (sq_nonneg _), sqrt_sq (pw v).le]

variable {s : ℝ} (ps : ∀ _ : Place E, 0 < s) (mem : χ ∈ dualModule M.carrierModule)

include mem in
private theorem periodShearMeanShift (b : E) (y : 𝓞 E) :
    ∑' ξ : dualModule M.carrierModule,
      (dualModLaw M.carrierModule (periodStretchMetric positive nz ps) 0) ξ *
        .ofReal (periodShearGamma w fun v => v ((ξ : ι → E) ⬝ᵥ axis P χ-(b+y))) =
    ∑' ξ : dualModule M.carrierModule,
      ENNReal.ofReal (exp (-π*(periodStretchMetric positive nz pw).dualSq (fun v => v b • atPlace v χ) ξ) /
        dualModMass M.carrierModule (periodStretchMetric positive nz ps) 0) *
          .ofReal (periodShearGamma (fun _ => s) fun v => v ((ξ : ι → E) ⬝ᵥ axis P χ)+v y) := by
  let H := periodStretchMetric positive nz ps
  let law := dualModLaw M.carrierModule H 0
  have mpos : 0 < dualModMass M.carrierModule H 0 := gaussianSum_pos (gaussSummable_dualSq M _ _)
  rw [← (Equiv.addRight (y • (⟨χ, mem⟩ : dualModule M.carrierModule))).tsum_eq]
  refine tsum_congr fun ξ => ?_
  have weightS := periodShearExpDual positive nz ps ξ y 0
  have weightW := periodShearExpDual positive nz pw ξ 0 b
  simp only [map_zero, zero_smul, add_zero, sub_zero] at weightS weightW
  have law_eq (x : dualModule M.carrierModule) :
      law x = .ofReal (exp (-π*H.dualSq 0 x) / dualModMass M.carrierModule H 0) := by
    rw [← ENNReal.ofReal_toReal (law.apply_ne_top x)]
    exact congrArg _ (gaussianLaw_real (gaussSummable_dualSq M _ _) x)
  change law (ξ+y • (⟨χ,mem⟩ : dualModule M.carrierModule)) * _ = _
  rw [law_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), weightW]
  change ENNReal.ofReal (exp (-π*H.dualSq (fun _ => 0) ((ξ : ι → E)+(y : E) • χ)) / _ *
    periodShearGamma w fun v => v (((ξ : ι → E)+(y : E) • χ) ⬝ᵥ axis P χ-(b+y))) = _
  have v0 : Place E := Classical.arbitrary _
  have axisEq := periodAxisDot v0 (positive v0) nz
  dsimp only [H]
  simp only [weightS, add_dotProduct, smul_dotProduct, axisEq, smul_eq_mul, mul_one,
    add_sub_add_right_eq_sub, map_sub]
  congr 1
  ring

set_option maxHeartbeats 2300000 in
include mem in
/-- The change of exceptional variance in the first-moment estimate.
The denominator contributes its field norm through the ring cosets. -/
theorem periodShearMeanValue_of_shifted_bound
    (dim : finrank ℚ E = n)
    {J : ℝ} (hJ : 0 ≤ J)
    (shifted : ∀ x : Place E → ℝ, (∑' z : 𝓞 E, ENNReal.ofReal (periodShearGamma (fun _ => s)
      (fun v => x v + v (z : E)))) ≤ ENNReal.ofReal ((J*s)^n)) (mass : (periodStretchMetric positive nz pw).mass (sharpMod M.carrierModule) ≤ 3/2)
    {c : 𝓞 E} (hc : (c : E) ≠ 0) :
    ∑' ξ : dualModule M.carrierModule, (dualModLaw M.carrierModule (periodStretchMetric positive nz ps) 0) ξ *
      ∑' z : 𝓞 E, ENNReal.ofReal (periodShearGamma w fun v => v ((ξ : ι → E) ⬝ᵥ axis P χ-z/c)) ≤
      ENNReal.ofReal (3/2*J^n*(∏ v : Place E, |v c|)*∏ v, w v) := by
  let Z := periodStretchMetric positive nz pw
  let H := periodStretchMetric positive nz ps
  let law := dualModLaw M.carrierModule H 0
  have mpos : 0 < dualModMass M.carrierModule H 0 := gaussianSum_pos (gaussSummable_dualSq M _ _)
  have spos : 0 < s := ps (Classical.arbitrary _)
  have prod_pos : 0 < ∏ v, w v := Finset.prod_pos fun v _ => pw v
  obtain ⟨C, hC, poisson⟩ := exists_dualModMass_bounds M
  have lower := (poisson H).1
  have ub (b : E) := (poisson Z).2 fun v => v b • atPlace v χ
  change C*(∏ v, √((periodStretchMetric positive nz ps).gram v).det) ≤ _ at lower
  rw [periodStretchDet, Finset.prod_const, Finset.card_univ, card_place, dim] at lower
  have coset (b : E) :
      ∑' y : 𝓞 E, ∑' ξ : dualModule M.carrierModule,
        law ξ * ENNReal.ofReal (periodShearGamma w fun v => v ((ξ : ι → E) ⬝ᵥ axis P χ-(b+y))) ≤
        ENNReal.ofReal (3/2*J^n*∏ v, w v) := by
    have upper := ub b
    change _ ≤ C*(∏ v, √((periodStretchMetric positive nz pw).gram v).det)*_ at upper
    rw [periodStretchDet] at upper
    replace upper := upper.trans (mul_le_mul_of_nonneg_left mass (by positivity))
    simp only [law, H, periodShearMeanShift positive nz pw ps mem]
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum fun (ξ : dualModule M.carrierModule) =>
      mul_le_mul_right (shifted (fun v => v ((ξ : ι → E) ⬝ᵥ axis P χ))) _).trans ?_
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((gaussSummable_dualSq M _ _).div_const _), tsum_div_const, ← ENNReal.ofReal_mul' (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    set D := ∏ v : Place E, √((P.map v).det / axisVal (P.map v) (atPlace v χ))
    have D_pos : 0 < D := Finset.prod_pos fun v _ => sqrt_pos.2
      (div_pos (positive v).det_pos (axisVal_pos (positive v) (mt (atPlace_eq_zero v).1 nz)))
    calc
      _ ≤ C*(D*∏ v, w v)*(3/2)/(C*(D*s^n))*(J*s)^n := by gcongr; exact upper
      _ = _ := by rw [mul_pow]; field_simp
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine (periodShearCosetNorm hc (F := fun b =>
    ∑' ξ : dualModule M.carrierModule, law ξ *
      ENNReal.ofReal (periodShearGamma w fun v => v ((ξ : ι → E) ⬝ᵥ axis P χ-b))) coset).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, mul_comm (∏ v, _)]

include mem in
theorem periodShearMeanValue_of_mass
    (dim : finrank ℚ E = n)
    (shifted : ∀ x : Place E → ℝ, (∑' z : 𝓞 E, ENNReal.ofReal (periodShearGamma (fun _ => s)
      (fun v => x v + v (z : E)))) ≤ ENNReal.ofReal ((2*s)^n)) (mass : (periodStretchMetric positive nz pw).mass (sharpMod M.carrierModule) ≤ 3/2)
    {c : 𝓞 E} (hc : (c : E) ≠ 0) :
    ∑' ξ : dualModule M.carrierModule, (dualModLaw M.carrierModule (periodStretchMetric positive nz ps) 0) ξ *
      ∑' z : 𝓞 E, ENNReal.ofReal (periodShearGamma w fun v => v ((ξ : ι → E) ⬝ᵥ axis P χ-z/c)) ≤
      ENNReal.ofReal (3/2*2^n*(∏ v : Place E, |v c|)*∏ v, w v) :=
  periodShearMeanValue_of_shifted_bound positive nz pw ps mem dim (by norm_num : (0 : ℝ) ≤ 2) shifted mass hc

end General

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : HermitianLattice E ι} [M.Full] {P : Matrix ι ι E} {χ : ι → E}
variable (positive : TotPos P) (nz : χ ≠ 0) {w : Place E → ℝ} (pw : ∀ v, 0 < w v)
variable {s : ℝ} (ps : ∀ _ : Place E, 0 < s) (mem : χ ∈ dualModule M.carrierModule)

include mem in

theorem periodShearMeanValue (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (hs : 1 ≤ s) (mass : (periodStretchMetric positive nz pw).mass (sharpMod M.carrierModule) ≤ 3/2)
    {c : 𝓞 E} (hc : (c : E) ≠ 0) :
    ∑' ξ : dualModule M.carrierModule, (dualModLaw M.carrierModule (periodStretchMetric positive nz ps) 0) ξ *
      ∑' z : 𝓞 E, ENNReal.ofReal (periodShearGamma w fun v => v ((ξ : ι → E) ⬝ᵥ axis P χ-z/c)) ≤
      ENNReal.ofReal (3/2*2^n*(∏ v : Place E, |v c|)*∏ v, w v) :=
  periodShearMeanValue_of_mass positive nz pw ps mem
    (by simpa using finrank_eq_card_basis θ)
    (periodIntegerShiftedMass_le hz pres size hs) mass hc

end PrimeFiltration.OneField
