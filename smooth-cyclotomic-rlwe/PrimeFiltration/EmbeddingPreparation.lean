import PrimeFiltration.EmbeddingEvaluation
import PrimeFiltration.EmbeddingSqrt
import PrimeFiltration.PeriodFieldArithmetic

namespace PrimeFiltration.OneField
open QL NumberField Module Matrix Finset

/-- Evaluate written coefficients using one row of a rational approximation
to the period embedding matrix. -/
def evaluateAtApproximation {n : ℕ} (basisValues coeff : Fin n → ℚ) : ℚ :=
  coeff ⬝ᵥ basisValues

theorem evaluateAtApproximation_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {basisValues coeff : ∀ i, Fin (n i) → ℚ} (hb : Poly Γ basisValues) (hc : Poly Γ coeff) :
    Poly Γ fun i => evaluateAtApproximation (basisValues i) (coeff i) :=
  Poly.dotProduct (Poly.const (1 : ℚ)) hc hb

theorem evaluateAtApproximation_error {E : Type} [Field E] [NumberField E] {n : ℕ}
    (θ : Basis (Fin n) ℚ E) (v : Place E) (basisValues coeff : Fin n → ℚ) {δ : ℝ}
    (err : ∀ i, |(basisValues i : ℝ) - v (θ i)| ≤ δ) :
    |(evaluateAtApproximation basisValues coeff : ℝ) - v (θ.equivFun.symm coeff)| ≤
      δ * ∑ i, |(coeff i : ℝ)| := by
  have actual : v (θ.equivFun.symm coeff) = ∑ i, (coeff i : ℝ) * v (θ i) := by
    simp [Basis.equivFun_symm_apply, Algebra.smul_def]
  rw [actual]
  simp only [evaluateAtApproximation, dotProduct, Rat.cast_sum, Rat.cast_mul, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => by
    rw [← mul_sub, abs_mul, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (err i) (abs_nonneg _))

/-- Evaluate one written factor and take the square root of its evaluated
weight at the requested precision. -/
noncomputable def preparePlaceFactor {n : ℕ} (k : ℕ)
    (basisValues weight coeff : Fin n → ℚ) : ℚ :=
  writePlaceFactor k (evaluateAtApproximation basisValues weight)
    (evaluateAtApproximation basisValues coeff)

theorem preparePlaceFactor_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {basisValues weight coeff : ∀ i, Fin (n i) → ℚ} (hk : PolyU Γ k)
    (hb : Poly Γ basisValues) (hw : Poly Γ weight) (hc : Poly Γ coeff) :
    Poly Γ fun i => preparePlaceFactor (k i) (basisValues i) (weight i) (coeff i) :=
  writePlaceFactor_poly hk (evaluateAtApproximation_poly hb hw) (evaluateAtApproximation_poly hb hc)

theorem preparePlaceFactor_error {E : Type} [Field E] [NumberField E] {n : ℕ}
    (θ : Basis (Fin n) ℚ E) (v : Place E) (k : ℕ)
    (basisValues weight coeff : Fin n → ℚ) {δ e d M : ℝ}
    (err : ∀ i, |(basisValues i : ℝ) - v (θ i)| ≤ δ)
    (weightPos : 0 ≤ v (θ.equivFun.symm weight)) (he : 0 ≤ e)
    (weightBudget : δ * ∑ i, |(weight i : ℝ)| ≤ e^2)
    (coeffBudget : δ * ∑ i, |(coeff i : ℝ)| ≤ d)
    (coeffBound : |(evaluateAtApproximation basisValues coeff : ℝ)| ≤ M) :
    |(preparePlaceFactor k basisValues weight coeff : ℝ) -
      √(v (θ.equivFun.symm weight)) * v (θ.equivFun.symm coeff)| ≤
        ((2⁻¹ : ℝ)^k + e) * M + √(v (θ.equivFun.symm weight)) * d :=
  writePlaceFactor_error k _ _ weightPos he
    ((evaluateAtApproximation_error θ v basisValues weight err).trans weightBudget)
    ((evaluateAtApproximation_error θ v basisValues coeff err).trans coeffBudget) coeffBound

/-- The trace dual uses the real period value, its cell size and the conductor. -/
def approximateDual (p h : ℕ) (periodValue : ℚ) : ℚ := (periodValue - h) / p

theorem approximateDual_poly {Γ : Ctx} {p h : Γ.ι → ℕ} {x : Γ.ι → ℚ}
    (hp : Poly Γ p) (hh : Poly Γ h) (hx : Poly Γ x) :
    Poly Γ fun i => approximateDual (p i) (h i) (x i) := by
  unfold approximateDual
  poly

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem approximateDual_error (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (v : Place F) (i : Fin n) (value : ℚ) {δ : ℝ} (err : |(value : ℝ) - v (θ i)| ≤ δ) :
    |(approximateDual p (A i).card value : ℝ) - v (θ.traceDual i)| ≤ δ / (p : ℝ) := by
  obtain ⟨⟨H, cells⟩, part, neg, lifts⟩ := pres
  have nozero (a : Fin n) : 0 ∉ A a := by
    obtain ⟨r, hr⟩ := cells a
    intro mem
    obtain ⟨u, eq⟩ := (hr 0).mp mem
    exact (mul_ne_zero r.ne_zero ((u : (ZMod p)ˣ).ne_zero)) eq.symm
  have apart (a b : Fin n) (ne : a ≠ b) : Disjoint (A a) (A b) := by
    refine disjoint_left.mpr fun t ta tb => ne ((part t (fun z => nozero a (z ▸ ta))).unique ta tb)
  have h := congrArg v (realPeriodDual hz F θ A lifts nozero neg apart size i)
  simp only [map_mul, map_sub, map_natCast] at h
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have dual : v (θ.traceDual i) = (v (θ i) - (finrank F K : ℝ)) / p := by
    apply (eq_div_iff hp.ne').2
    rw [mul_comm, h]
  rw [dual, approximateDual, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast, size i]
  rw [← sub_div, show (value : ℝ) - finrank F K - (v (θ i) - finrank F K) =
    (value : ℝ) - v (θ i) by ring, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right err hp.le

end PrimeFiltration.OneField
