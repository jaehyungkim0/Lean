import PrimeFiltration.PeriodFieldArithmetic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

/-- The trace of multiplication in period coordinates. -/
def writtenPeriodTrace {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (x : Fin n → ℚ) : ℚ :=
  (periodRegular T x).trace

theorem writtenPeriodTrace_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, Fin (n i) → ℚ} (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => writtenPeriodTrace (T i) (x i) :=
  Poly.trace (Poly.const (1 : ℚ)) (periodRegular_poly hT hx)

/-- Compute the signed field discriminant in the integral period basis. -/
def writtenPeriodDiscriminant {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) : ℚ :=
  (Matrix.of fun i j => writtenPeriodTrace T (fun k => T k i j) : Matrix (Fin n) (Fin n) ℚ).det

theorem writtenPeriodDiscriminant_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} (hn : PolyU Γ n) (hT : Poly Γ T) :
    Poly Γ fun i => writtenPeriodDiscriminant (T i) := by
  let e := PolyEnum.fin hn
  have A : Poly Γ fun i => (Matrix.of fun j k => writtenPeriodTrace (T i) (fun t => T i t j k) :
        Matrix (Fin (n i)) (Fin (n i)) ℚ) := by
    apply Poly.lam e
    apply Poly.lam e.weaken
    let Δ := (Γ.all fun i => Fin (n i)).all fun p => Fin (n p.1)
    have a : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
    have b : Poly Δ fun q => q.2.1 := Poly.var
    apply writtenPeriodTrace_poly hT.weaken.weaken
    apply Poly.lam e.weaken.weaken
    exact ((hT.weaken.weaken.weaken.app Poly.var).app a.weaken).app b.weaken
  exact Poly.det (Poly.const (1 : ℚ)) A

theorem writtenPeriodTrace_eq_of_table {n : ℕ} {F : Type} [Field F] [Algebra ℚ F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (x : Fin n → ℚ) :
    writtenPeriodTrace T x = Algebra.trace ℚ F (θ.equivFun.symm x) := by
  rw [writtenPeriodTrace, periodRegular_eq_of_table hT, Algebra.trace_eq_matrix_trace θ]

/-- The written discriminant computes the field discriminant whenever
the supplied rational coordinate basis comes from an integral basis. -/
theorem writtenPeriodDiscriminant_eq_of_table {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F))
    (hB : ∀ i, (B i : F) = θ i) :
    writtenPeriodDiscriminant T = (NumberField.discr F : ℚ) := by
  classical
  let D : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => writtenPeriodTrace T (fun k => T k i j)
  have gram : D = Algebra.traceMatrix ℚ θ := by
    ext i j
    change writtenPeriodTrace T (fun k => T k i j) = _
    rw [writtenPeriodTrace_eq_of_table hT, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    congr 1
    apply θ.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    exact funext fun k => hT k i j
  have eb : B.localizationLocalization ℚ (nonZeroDivisors ℤ) F = θ := by
    ext i
    exact (Basis.localizationLocalization_apply ..).trans (hB i)
  change D.det = _
  rw [gram, ← Algebra.discr_def, ← eb, ← NumberField.discr_eq_discr F B]
  exact Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) F B

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem writtenPeriodTrace_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    writtenPeriodTrace T x = Algebra.trace ℚ F (θ.equivFun.symm x) :=
  writtenPeriodTrace_eq_of_table (periodMultiplicationTable_eq hz pres size) x

set_option maxHeartbeats 1300000 in
theorem writtenPeriodDiscriminant_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    writtenPeriodDiscriminant T = (NumberField.discr F : ℚ) := by
  intro T
  have gram : (Matrix.of fun i j => writtenPeriodTrace T (fun k => T k i j)) = Algebra.traceMatrix ℚ θ := by
    apply Matrix.ext
    intro i j
    change writtenPeriodTrace T (fun k => T k i j) = _
    rw [writtenPeriodTrace_eq hz pres size, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    congr 1
    apply θ.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext k
    exact periodMultiplicationTable_eq hz pres size k i j
  have integrality (j : Fin n) : IsIntegral ℤ (θ j) := by
    apply (isIntegral_algebraMap_iff (B := K)).mp
    change IsIntegral ℤ (θ j : K)
    rw [pres.2.2.2 j]
    exact IsIntegral.sum _ fun a _ => (hz.isIntegral (Fact.out : p.Prime).pos).pow a.val
  have first (i : Fin n) (j : Module.Free.ChooseBasisIndex ℤ (𝓞 F)) :
      IsIntegral ℤ (θ.toMatrix (NumberField.integralBasis F) i j) := by
    rw [Basis.toMatrix_apply, NumberField.integralBasis_apply]
    let z : 𝓞 F := RingOfIntegers.basis F j
    change IsIntegral ℤ (θ.repr (z : F) i)
    exact integralPeriodCoordinates hz pres _ z.2 _
  have second (i : Module.Free.ChooseBasisIndex ℤ (𝓞 F)) (j : Fin n) :
      IsIntegral ℤ ((NumberField.integralBasis F).toMatrix θ i j) := by
    rw [Basis.toMatrix_apply]
    let q : 𝓞 F := ⟨θ j, integrality j⟩
    change IsIntegral ℤ ((NumberField.integralBasis F).repr (algebraMap (𝓞 F) F q) i)
    rw [NumberField.integralBasis_repr_apply]
    exact isIntegral_intCast _
  unfold writtenPeriodDiscriminant
  rw [gram, ← Algebra.discr_def]
  exact (Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral F first second).trans (NumberField.coe_discr F).symm

end PrimeFiltration.OneField
