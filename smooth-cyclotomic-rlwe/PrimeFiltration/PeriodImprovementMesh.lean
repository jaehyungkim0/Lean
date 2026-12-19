import PrimeFiltration.PeriodImprovementReduction
import PrimeFiltration.PeriodReset

namespace PrimeFiltration.OneField
open QL QL.Descent QL.RankTwo Matrix Module NumberField
open scoped MatrixOrder

theorem periodShearRound_eq_entry {n p r : ℕ} (hp : 0 < p) (hr : 0 < r) (t : Fin n → ℚ) :
    periodShearRound p (r : ℚ) t = roundedEntry (16*p*r) t := by
  let Q := 16*p*r
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have Qcast : (Q : ℚ) = 16*(p : ℚ)*(r : ℚ) := by simp [Q]
  funext a
  change (periodShearMesh p (r : ℚ)) *
    (round (t a / periodShearMesh p (r : ℚ)) : ℤ) = (gridNumerator Q (t a) : ℚ) / Q
  have inv : periodShearMesh p (r : ℚ) = 1/(Q : ℚ) := by rw [Qcast]; rfl
  rw [inv, div_div_eq_mul_div, div_one, mul_comm (t a), round_eq]
  rw [gridNumerator]
  ring

variable {E : Type} [Field E] [NumberField E]

theorem periodShearGramComparison {r : ℚ} (hr : 0 < r) {t t' : E}
    (near : ∀ v : Place E, |(r : ℝ) * (v t - v t')| ≤ 1/16) :
    TotLe (((2/3 : ℚ) : E) • gram r t) (gram r t') ∧
      TotLe (gram r t') (((3/2 : ℚ) : E) • gram r t) := by
  have hR : (0 : ℝ) < r := Rat.cast_pos.2 hr
  have point (v : Place E) (z : Fin 2 → ℝ) :
      (2/3 : ℝ) * (z ⬝ᵥ (gram r t).map v *ᵥ z) ≤ z ⬝ᵥ (gram r t').map v *ᵥ z ∧
      z ⬝ᵥ (gram r t').map v *ᵥ z ≤ (3/2 : ℝ) * (z ⬝ᵥ (gram r t).map v *ᵥ z) := by
    rw [dot_gram_map, dot_gram_map]
    simpa only [shearNorm, sq, mul_assoc, mul_left_comm, mul_comm] using
      shearNormComparison (r : ℝ) (v t) (v t') (z 0) (z 1) hR (near v)
  have symm (v : Place E) (x : E) := (isSymm_gram r x).map v
  refine ⟨smul_totLe_iff.2 fun v => (le_iff_quad ((symm v t).smul _) (symm v t')).2 fun z => ?_,
    totLe_smul_iff.2 fun v => (le_iff_quad (symm v t') ((symm v t).smul _)).2 fun z => ?_⟩
  · simpa [quad_apply, smul_mulVec] using (point v z).1
  · simpa [quad_apply, smul_mulVec] using (point v z).2

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- Exact comparison for the written period-grid rank-two query. -/
theorem periodShearRound_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    {r : ℕ} (hr : 0 < r) (x : Fin n → ℚ) :
    let t := θ.equivFun.symm x
    let t' := θ.equivFun.symm (periodShearRound p (r : ℚ) x)
    TotLe (((2/3 : ℚ) : F) • gram (r : ℚ) t) (gram (r : ℚ) t') ∧
      TotLe (gram (r : ℚ) t') (((3/2 : ℚ) : F) • gram (r : ℚ) t) := by
  intro t t'
  have hR : (0 : ℚ) < r := Nat.cast_pos.2 hr
  have hRR : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hp := (Fact.out : p.Prime).pos
  have pR : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have Q := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 16) hp) hr
  apply periodShearGramComparison hR
  intro v
  have eq : t' = θ.equivFun.symm (roundedEntry (16*p*r) x) :=
    congrArg θ.equivFun.symm (periodShearRound_eq_entry hp hr x)
  have b := entryMeshError hz pres v (16*p*r) Q x
  have e : |v t - v t'| ≤ (p : ℝ)/(2*(16*p*r : ℕ)) := by
    rw [abs_sub_comm, eq]
    exact b
  push_cast
  rw [abs_mul, abs_of_pos hRR]
  refine (mul_le_mul_of_nonneg_left e hRR.le).trans ?_
  push_cast
  field_simp
  nlinarith

end PrimeFiltration.OneField
