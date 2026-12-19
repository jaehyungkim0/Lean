import QL.Data.Real.Trig
import QL.Data.Sets.Finset
import PrimeFiltration.PeriodReset

namespace PrimeFiltration

open QL Module NumberField OneField

private theorem power_exp_re (p a t : ℕ) :
    ((Complex.exp ((↑(2 * Real.pi * ((a : ℝ) / p)) : ℂ) * Complex.I))^t).re =
      Real.cos (2 * Real.pi * (((a : ℚ) * t / p : ℚ) : ℝ)) := by
  rw [← Complex.exp_nat_mul]
  have eq : (t : ℂ) * (↑(2 * Real.pi * ((a : ℝ) / p)) * Complex.I) =
      (↑(2 * Real.pi * (((a : ℚ) * t / p : ℚ) : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [eq, Complex.exp_re]
  simp

/-- Every real place is represented by a multiplier in the finite conductor
range. This is the semantic coverage statement for enumeration of labels. -/
theorem exists_cyclotomic_cosineLabel {p : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    {ζ : K} {F : IntermediateField ℚ K} (hz : IsPrimitiveRoot ζ p) (v : Place F) :
    ∃ a < p, a.Coprime p ∧ ∃ σ : K →+* ℂ,
      (∀ x : F, σ (x : K) = (v x : ℂ)) ∧
      σ ζ = Complex.exp ((↑(2 * Real.pi * ((a : ℝ) / p)) : ℂ) * Complex.I) := by
  let _ : Algebra F ℂ := (Complex.ofRealHom.comp v).toAlgebra
  let σ : K →ₐ[F] ℂ := IsAlgClosed.lift
  have root : IsPrimitiveRoot (σ ζ) p := hz.map_of_injective σ.injective
  obtain ⟨a, ha, coprime, eq⟩ :=
    (Complex.isPrimitiveRoot_iff (σ ζ) p (NeZero.ne p)).mp root
  refine ⟨a, ha, coprime, σ.toRingHom, fun x => σ.commutes x, eq.symm.trans ?_⟩
  congr 1
  push_cast
  ring

/-- Evaluate rational ambient power coordinates at a labelled real place. -/
noncomputable def powerCosineEval {n : ℕ} (m k a : ℕ) (x : Fin n → ℚ) : ℚ :=
  ∑ j, x j * cosQ k ((a : ℚ) * j.val / m)

theorem powerCosineEval_poly {Γ : Ctx} {m k a n : Γ.ι → ℕ} {x : ∀ i, Fin (n i) → ℚ}
    (hm : Poly Γ m) (hk : PolyU Γ k) (ha : Poly Γ a) (hx : Poly Γ x) :
    Poly Γ fun i => powerCosineEval (m i) (k i) (a i) (x i) := by
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ hx.enum_of_fun)
  apply (hx.weaken.app Poly.var).rat_mul
  apply Poly.cosQ hk.weaken
  exact (ha.weaken.rat_natCast.rat_mul Poly.var.fin_val.rat_natCast).rat_div hm.weaken.rat_natCast

/-- Approximation error for an embedding with the specified multiplier. -/
theorem powerCosineEval_error {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    {F : IntermediateField ℚ K} (v : Place F) (a : ℕ) (σ : K →+* ℂ)
    (extPlace : ∀ x : F, σ (x : K) = (v x : ℂ))
    (hr : σ ζ = Complex.exp ((↑(2 * Real.pi * ((a : ℝ) / m)) : ℂ) * Complex.I))
    (u : F) (k : ℕ) :
      let x := (root.powerBasis ℚ).basis.equivFun (u : K)
      |(powerCosineEval m k a x : ℝ) - v u| ≤ (∑ j, |(x j : ℝ)|) * (2⁻¹ : ℝ)^k := by
  intro x
  let b := (root.powerBasis ℚ).basis
  have decomp : ∑ j, x j • b j = (u : K) := b.sum_repr _
  have h := congrArg (fun t : K => (σ t).re) decomp
  have pow (j) : b j = ζ^j.val := by
    rw [show b j = (root.powerBasis ℚ).gen ^ j.val from (root.powerBasis ℚ).basis_eq_pow j,
      root.powerBasis_gen ℚ]
  simp only [Rat.smul_def, pow, map_sum, map_mul, map_ratCast, map_pow,
    hr, Complex.re_sum, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero,
    power_exp_re, extPlace, Complex.ofReal_re] at h
  rw [← h]
  simp only [powerCosineEval, Rat.cast_sum, Rat.cast_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_cosQ_sub_le _ _) (abs_nonneg _)

/-- The same label works at all precisions and for every element of the subfield. -/
theorem exists_powerCosineEval_label {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    {F : IntermediateField ℚ K} (v : Place F) :
    ∃ a < m, a.Coprime m ∧ ∀ (u : F) (k : ℕ),
      let x := (root.powerBasis ℚ).basis.equivFun (u : K)
      |(powerCosineEval m k a x : ℝ) - v u| ≤ (∑ j, |(x j : ℝ)|) * (2⁻¹ : ℝ)^k := by
  obtain ⟨a,lt,cp,σ,extPlace,hr⟩ := exists_cyclotomic_cosineLabel root v
  exact ⟨a,lt,cp,powerCosineEval_error root v a σ extPlace hr⟩

/-- Extra precision covers the coefficient mass of the actual written vector. -/
noncomputable def powerCosineExtra {n : ℕ} (x : Fin n → ℚ) : ℕ :=
  ceilLog (∑ j, |x j|)

theorem powerCosineExtra_poly {Γ : Ctx} {n : Γ.ι → ℕ} {x : ∀ i, Fin (n i) → ℚ}
    (hx : Poly Γ x) : PolyU Γ fun i => powerCosineExtra (x i) := by
  apply polyU_ceilLog
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ hx.enum_of_fun)
  exact (hx.weaken.app Poly.var).rat_abs

theorem exists_powerCosineEval_precision {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    {F : IntermediateField ℚ K} (v : Place F) :
    ∃ a < m, a.Coprime m ∧ ∀ (u : F) (t : ℕ),
      let x := (root.powerBasis ℚ).basis.equivFun (u : K)
      |(powerCosineEval m (t + powerCosineExtra x) a x : ℝ) - v u| ≤ (2⁻¹ : ℝ)^t := by
  obtain ⟨a,lt,cp,h⟩ := exists_powerCosineEval_label root v
  refine ⟨a,lt,cp,fun u t => ?_⟩
  intro x
  apply (h u _).trans
  have bound := Rat.cast_le (K := ℝ).mpr (le_two_pow_ceilLog (∑ j, |x j|))
  push_cast at bound
  change (∑ j, |(x j : ℝ)|) * (2⁻¹ : ℝ)^(t + powerCosineExtra x) ≤ _
  calc
    _ ≤ (2 : ℝ)^(powerCosineExtra x) * (2⁻¹ : ℝ)^(t + powerCosineExtra x) :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by rw [pow_add, ← mul_left_comm, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]

end PrimeFiltration
