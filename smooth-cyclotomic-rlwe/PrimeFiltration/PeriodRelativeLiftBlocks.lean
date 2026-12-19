import PrimeFiltration.BlockLift
import PrimeFiltration.PeriodRelativeTraceGram

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField
open scoped Classical

variable {F L I J κ : Type} [Field F] [Field L] [NumberField L]
    [Algebra F L] [Fintype J] [Fintype κ] [DecidableEq κ]

/-- Trace-dual orthogonality in real-place notation. -/
theorem periodTraceDual_real (b : Basis κ ℚ L) (v w : Place L) :
    ∑ a, v (b a) * w (b.traceDual a) = if v = w then 1 else 0 := by
  classical
  let vc := RingHom.equivRatAlgHom L ℂ (Complex.ofRealHom.comp v)
  let wc := RingHom.equivRatAlgHom L ℂ (Complex.ofRealHom.comp w)
  have iff : vc = wc ↔ v = w := by
    constructor
    · intro e
      apply RingHom.ext
      intro x
      exact Complex.ofReal_injective (congrArg (fun q : L →ₐ[ℚ] ℂ => q x) e)
    · rintro rfl
      rfl
  apply Complex.ofReal_injective
  change Complex.ofRealHom (∑ a, v (b a) * w (b.traceDual a)) =
    Complex.ofRealHom (if v = w then 1 else 0)
  rw [map_sum]
  simp only [map_mul]
  have proof := embeddingSelector b vc wc
  change (∑ a, Complex.ofReal (v (b a)) * Complex.ofReal (w (b.traceDual a))) = _ at proof
  rw [iff] at proof
  change (∑ a, Complex.ofReal (v (b a)) * Complex.ofReal (w (b.traceDual a))) = _
  exact proof.trans (by split_ifs <;> simp)

/-- A lifted coordinate vector at one place of the upper field. -/
noncomputable def periodRelativeLiftVector
    (β : Basis J F (I → L)) (b : Basis κ ℚ L) (p : ℕ) (v : Place L) (x : I → L) :
    J → ℝ :=
  ∑ a, v (b a) • ((v.below F) ∘ β.equivFun (((p : L) * b.traceDual a) • x))

/-- The trace-dual sum is supported precisely in the selected extending
block, where it evaluates as p times the original vector. -/
theorem periodRelativeLiftVector_blocks [Fintype I]
    (β : Basis J F (I → L)) (b : Basis κ ℚ L) (p : ℕ) (v w : Place L)
    (above : w ∈ (v.below F).above L) (x : I → L) :
    upAt β w *ᵥ periodRelativeLiftVector β b p v x =
      if v = w then (p : ℝ) • (w ∘ x) else 0 := by
  classical
  unfold periodRelativeLiftVector
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, periodRelativeTraceGram_up β _ above, LinearEquiv.symm_apply_apply]
  funext i
  have calcValue (a : κ) :
      (v (b a) • (w ∘ (((p : L) * b.traceDual a) • x))) i =
        (v (b a) * w (b.traceDual a)) * ((p : ℝ) * w (x i)) := by
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, map_natCast]
    ring
  simp_rw [Finset.sum_apply, calcValue]
  rw [← Finset.sum_mul, periodTraceDual_real b v w]
  split_ifs <;> simp [Pi.smul_apply, Function.comp_apply]

end PrimeFiltration.OneField
