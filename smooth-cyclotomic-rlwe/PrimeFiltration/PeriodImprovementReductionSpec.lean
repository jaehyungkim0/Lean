import PrimeFiltration.PeriodImprovementMesh
import PrimeFiltration.PeriodIntegralMetric

namespace PrimeFiltration.OneField

open QL QL.Descent Matrix Module NumberField

private theorem integralPeriodCoordinates {p n : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} {E : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ E}
    {A : Fin n → Finset (ZMod p)} (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (w : Fin n → ℤ) :
    IsIntegral ℤ (θ.equivFun.symm fun a => (w a : ℚ)) := by
  apply (periodIntegralExpansion hz pres _).2
  refine ⟨w, (θ.equivFun_symm_apply _).symm, ?_⟩
  intro z h
  have coords := congrArg θ.equivFun h
  rw [LinearEquiv.apply_symm_apply] at coords
  funext a
  exact_mod_cast (congrFun (θ.repr_sum_self (fun i => (z i : ℚ))) a).symm.trans (congrFun coords a)

theorem periodAxisDot {E ι : Type} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι E} {χ : ι → E} (v : Place E) (pos : (P.map v).PosDef) (nz : χ ≠ 0) :
    χ ⬝ᵥ axis P χ = 1 := by
  apply v.injective
  rw [map_dotProduct, map_one]
  change (v ∘ χ) ⬝ᵥ (v ∘ axis P χ) = 1
  rw [comp_axis]
  apply dot_axis pos
  intro zero
  apply nz
  funext i
  apply v.injective
  change v (χ i) = v (0 : E)
  rw [map_zero]
  exact congrFun zero i

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

theorem writtenImprovementReduction_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    {P : Matrix (Fin r) (Fin r) E} {v : Place E} (pos : (P.map v).PosDef)
    (χ u ξ : Fin r → Fin n → ℚ)
    (nz : (fun i => θ.equivFun.symm (χ i)) ≠ 0)
    (hu : (fun i => θ.equivFun.symm (u i)) = axis P (fun i => θ.equivFun.symm (χ i)))
    {R : ℕ} (hR : 0 < R) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let out := writtenImprovementReduction p (R : ℚ) T χ u ξ
    let chi := fun i => θ.equivFun.symm (χ i)
    let sample := fun i => θ.equivFun.symm (ξ i)
    let reduced := fun i => θ.equivFun.symm (out.1 i)
    let t := reduced ⬝ᵥ axis P chi
    let rounded := θ.equivFun.symm out.2.2
    (∃ z : E, IsIntegral ℤ z ∧ reduced = sample - z • chi) ∧
      (fun i => θ.equivFun.symm (out.2.1 i)) = circ P chi sample ∧
      circ P chi reduced = circ P chi sample ∧
      TotLe (((2/3 : ℚ) : E) • RankTwo.gram (R : ℚ) t) (RankTwo.gram (R : ℚ) rounded) ∧
      TotLe (RankTwo.gram (R : ℚ) rounded) (((3/2 : ℚ) : E) • RankTwo.gram (R : ℚ) t) := by
  intro T out chi sample reduced t rounded
  let τ := periodDotProduct T ξ u
  let w (a : Fin n) : ℚ := periodShearInteger τ a
  let z := θ.equivFun.symm w
  have τeq : θ.equivFun.symm τ = sample ⬝ᵥ axis P chi :=
    (decode_periodDotProduct hz pres size ξ u).trans (congrArg _ hu)
  have sub (c : Fin n → ℚ) : (fun i =>
      θ.equivFun.symm ((ξ - periodWrittenFieldScale T c χ) i)) =
      sample - (θ.equivFun.symm c) • chi := by
    funext i
    change θ.equivFun.symm (ξ i - periodProduct T c (χ i)) = _
    rw [map_sub, decode_periodProduct hz pres size]
    rfl
  have red : reduced = sample - z • chi := sub w
  have projected : (fun i => θ.equivFun.symm (out.2.1 i)) = circ P chi sample := by
    change (fun i => θ.equivFun.symm ((ξ - periodWrittenFieldScale T τ χ) i)) = _
    rw [sub, τeq]
    rfl
  have tEq : t = θ.equivFun.symm (τ-w) := by
    change reduced ⬝ᵥ axis P chi = _
    rw [red, sub_dotProduct, smul_dotProduct, periodAxisDot v pos nz, smul_eq_mul,
      mul_one, map_sub, τeq]
  have invariance : circ P chi reduced = circ P chi sample := by
    have rt : reduced ⬝ᵥ axis P chi = sample ⬝ᵥ axis P chi - z := by
      change t = _
      rw [tEq, map_sub, τeq]
    unfold circ
    rw [rt, red, sub_smul]
    abel
  refine ⟨⟨z, integralPeriodCoordinates hz pres _, red⟩, projected, invariance, ?_⟩
  rw [tEq]
  exact periodShearRound_spec hz pres hR (τ-w)

end PrimeFiltration.OneField
