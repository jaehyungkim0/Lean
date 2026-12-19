import PrimeFiltration.PeriodRelativeLiftForm

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField
open scoped Classical

variable {F L I J κ : Type} [Field F] [Field L] [NumberField F] [NumberField L]
    [Algebra F L] [Fintype I] [Fintype κ] [Fintype J]
    [DecidableEq I] [DecidableEq κ]

omit [Fintype I] [NumberField F] in
/-- A child form integral on the restricted module of integral vectors gives
an integral lift in standard upper-field coordinates. -/
theorem periodRelativeLiftForm_integral (β : Basis J F (I → L)) (b : Basis κ ℚ L)
    (p : ℕ) (H : Matrix J J F)
    (basisIntegral : ∀ a, IsIntegral ℤ (b a))
    (dualIntegral : ∀ a, IsIntegral ℤ ((p : L) * b.traceDual a))
    (integral : ∀ x y : I → L, (∀ i, IsIntegral ℤ (x i)) → (∀ i, IsIntegral ℤ (y i)) →
      IsIntegral ℤ (β.equivFun x ⬝ᵥ H *ᵥ β.equivFun y)) :
    ∀ i j, IsIntegral ℤ (periodRelativeLiftForm β b p H i j) := by
  intro i j
  have vec (a : κ) (i k : I) :
      IsIntegral ℤ ((((p : L) * b.traceDual a) • Pi.single i (1 : L)) k) := by
    rw [Pi.smul_apply, smul_eq_mul]
    apply (dualIntegral a).mul
    by_cases e : i = k
    · simpa [e] using (isIntegral_one : IsIntegral ℤ (1 : L))
    · simpa [e] using (isIntegral_zero : IsIntegral ℤ (0 : L))
  classical
  unfold periodRelativeLiftForm periodRelativeLiftValue
  exact IsIntegral.sum _ fun a _ => IsIntegral.sum _ fun c _ =>
    ((basisIntegral a).mul (basisIntegral c)).mul ((integral _ _ (vec a i) (vec c j)).algebraMap)

end PrimeFiltration.OneField
