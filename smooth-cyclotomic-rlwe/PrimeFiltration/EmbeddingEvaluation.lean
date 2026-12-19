import PrimeFiltration.PeriodReset
import QL.Data.Real.Trig
import QL.Data.Sets.Finset

namespace PrimeFiltration.OneField
open QL NumberField Finset

/-- Approximate a written exponent cell at the real embedding induced by the
root of unity with multiplier `a`. -/
noncomputable def cosineCell (p k a : ℕ) (cell : Finset ℕ) : ℚ :=
  ∑ t ∈ cell, cosQ k ((a : ℚ) * t / p)

theorem cosineCell_poly {Γ : Ctx} {p k a : Γ.ι → ℕ} {cell : Γ.ι → Finset ℕ}
    (hp : Poly Γ p) (hk : PolyU Γ k) (ha : Poly Γ a) (hcell : Poly Γ cell) :
    Poly Γ fun i => cosineCell (p i) (k i) (a i) (cell i) := by
  unfold cosineCell
  apply Poly.finset_sum (Poly.const (1 : ℚ)) hcell
  apply Poly.cosQ hk.weaken
  poly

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

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Module.Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

omit [IsCyclotomicExtension {p} ℚ K] in
/-- Every real place is represented by a multiplier in the finite conductor
range. This is the semantic coverage statement for enumeration of labels. -/
theorem exists_cosineLabel (hz : IsPrimitiveRoot ζ p) (v : Place F) :
    ∃ a < p, a.Coprime p ∧ ∃ σ : K →+* ℂ,
      (∀ x : F, σ (x : K) = (v x : ℂ)) ∧
      σ ζ = Complex.exp ((↑(2 * Real.pi * ((a : ℝ) / p)) : ℂ) * Complex.I) := by
  let _ : Algebra F ℂ := (Complex.ofRealHom.comp v).toAlgebra
  let σ : K →ₐ[F] ℂ := IsAlgClosed.lift
  have root : IsPrimitiveRoot (σ ζ) p := hz.map_of_injective σ.injective
  obtain ⟨a, ha, coprime, eq⟩ :=
    (Complex.isPrimitiveRoot_iff (σ ζ) p (Fact.out : p.Prime).ne_zero).mp root
  refine ⟨a, ha, coprime, σ.toRingHom, fun x => σ.commutes x, eq.symm.trans ?_⟩
  congr 1
  push_cast
  ring

/-- The cosine approximations certify the period values for a correctly
labelled embedding. Each summand contributes at most the requested error. -/
theorem cosineCell_error (pres : IsPeriodPresentation ζ F θ A) (v : Place F)
    (σ : K →+* ℂ) (extendsPlace : ∀ x : F, σ (x : K) = (v x : ℂ))
    (a k : ℕ) (root : σ ζ = Complex.exp ((↑(2 * Real.pi * ((a : ℝ) / p)) : ℂ) * Complex.I))
    (j : Fin n) :
    |(cosineCell p k a ((A j).image ZMod.val) : ℝ) - v (θ j)| ≤
      ((A j).card : ℝ) * (2⁻¹ : ℝ)^k := by
  have eval := congrArg Complex.re (extendsPlace (θ j))
  rw [pres.2.2.2 j] at eval
  simp only [period, map_sum, map_pow, root, Complex.re_sum, power_exp_re, Complex.ofReal_re] at eval
  rw [← eval]
  simp only [cosineCell, Rat.cast_sum]
  rw [Finset.sum_image (fun _ _ _ _ h => ZMod.val_injective p h), ← Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum fun t (_ : t ∈ A j) => abs_cosQ_sub_le k ((a : ℚ) * t.val / p))

end PrimeFiltration.OneField
