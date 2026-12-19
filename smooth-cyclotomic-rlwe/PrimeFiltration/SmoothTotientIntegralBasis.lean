import PrimeFiltration.CyclotomicRelativeBasis
import QL.LinAlg.Hermite.Basic

namespace PrimeFiltration

open Module NumberField QL
open scoped nonZeroDivisors

/-- Hermite reduction of the ring of integers in any integral rational basis yields an
integer basis with all rational change-of-basis entries between zero and one. -/
theorem exists_integerBasis_in_unitBox {F : Type} [Field F] [NumberField F] {n : ℕ}
    (v : Basis (Fin n) ℚ F) (integral : ∀ i, IsIntegral ℤ (v i)) :
    ∃ β : Basis (Fin n) ℤ (𝓞 F), ∀ i j, v.repr (β i : F) j ∈ Set.Icc 0 1 := by
  classical
  let B := RingOfIntegers.basis F
  let coord := (v.equivFun.toLinearMap.restrictScalars ℤ).comp
    ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
  let cast : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) :=
    LinearMap.pi fun i => (Algebra.linearMap ℤ ℚ).comp (LinearMap.proj i)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰
    (fun t : Free.ChooseBasisIndex ℤ (𝓞 F) × Fin n => coord (B t.1) t.2)
  choose a ha using hd
  let q : ℤ := (d : ℤ)^2
  have pos : 0 < q := sq_pos_of_ne_zero (nonZeroDivisors.ne_zero d.property)
  let f : 𝓞 F →ₗ[ℤ] (Fin n → ℤ) := B.constr ℤ fun i j => (d : ℤ) * a (i,j)
  have identity : cast.comp f = q • coord := by
    apply B.ext
    intro i
    funext j
    change ((f (B i) j : ℤ) : ℚ) = (q : ℚ) * coord (B i) j
    rw [show f (B i) = _ from B.constr_basis ℤ _ i, Int.cast_mul]
    have h := ha (i,j)
    change ((a (i,j) : ℤ) : ℚ) = (d : ℤ) • coord (B i) j at h
    rw [h, zsmul_eq_mul]
    simp [q, pow_two, mul_assoc]
  have scales (x : 𝓞 F) (j : Fin n) : (f x j : ℚ) = (q : ℚ) * v.repr (x : F) j :=
    congrFun (LinearMap.congr_fun identity x) j
  have posQ : (0 : ℚ) < q := by exact_mod_cast pos
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply v.ext_elem
    intro i
    exact mul_left_cancel₀ posQ.ne' ((scales x i).symm.trans
      ((congrArg (fun z : Fin n → ℤ => (z i : ℚ)) h).trans (scales y i)))
  have full (z : Fin n → ℤ) : q • z ∈ f.range := by
    let u (i : Fin n) : 𝓞 F := ⟨v i, integral i⟩
    let x : 𝓞 F := ∑ i, z i • u i
    refine ⟨x, funext fun j => Int.cast_injective (α := ℚ) ?_⟩
    rw [scales]
    have hx : (x : F) = v.equivFun.symm (fun i => (z i : ℚ)) := by
      change algebraMap (𝓞 F) F (∑ i, z i • u i) = _
      rw [map_sum, v.equivFun_symm_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul]
      change z i • v i = (z i : ℚ) • v i
      simp [Algebra.smul_def]
    rw [hx]
    change (q : ℚ) * v.equivFun (v.equivFun.symm _) j = _
    rw [LinearEquiv.apply_symm_apply]
    simp [Pi.smul_apply]
  let H := hnfBasis n f.range
  obtain ⟨normal, span⟩ := hnfBasis_spec_of_smul_mem pos.ne' full
  let base := Basis.span normal.linearIndependent
  let e : 𝓞 F ≃ₗ[ℤ] rowSpan H := (LinearEquiv.ofInjective f inj).trans
    (LinearEquiv.ofEq _ _ span.symm)
  let β := base.map e.symm
  refine ⟨β, fun i j => ?_⟩
  have value : f (β i) = H.row i := by
    have h := congrArg Subtype.val (e.apply_symm_apply (base i))
    exact h.trans (Basis.coe_span_apply _ _)
  have limits := normal.entry_mem pos (fun z => span.symm ▸ full z) i j
  have eq := scales (β i) j
  rw [value] at eq
  change ((H i j : ℤ) : ℚ) = _ at eq
  have lo : (0 : ℚ) ≤ (H i j : ℤ) := by exact_mod_cast limits.1
  have hi : ((H i j : ℤ) : ℚ) ≤ q := by exact_mod_cast limits.2
  exact ⟨nonneg_of_mul_nonneg_right (eq ▸ lo) posQ, (mul_le_mul_iff_right₀ posQ).mp
    (by rw [← eq, mul_one]; exact hi)⟩

/-- Every intermediate field has an integral basis whose values at every infinite place
are bounded by the conductor, including for non-real fields and non-squarefree conductors. -/
theorem cyclotomic_subfield_small_integerBasis {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (F : IntermediateField ℚ K) :
    ∃ β : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F), ∀ i (w : InfinitePlace F), w (β i : F) ≤ m := by
  obtain ⟨v, integral, bound⟩ := cyclotomic_exists_boundedIntegralBasis (F := ℚ) root F
  obtain ⟨β, box⟩ := exists_integerBasis_in_unitBox v integral
  refine ⟨β, fun i w => ?_⟩
  calc
    w (β i : F) = w (∑ j, v.repr (β i : F) j • v j) := congrArg w (v.sum_repr _).symm
    _ ≤ ∑ j, w (v.repr (β i : F) j • v j) := w.val.sum_le _ _
    _ ≤ ∑ _j : Fin (finrank ℚ F), (finrank F K : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Algebra.smul_def, map_mul]
      change w ((v.repr (β i : F) j : ℚ) : F) * _ ≤ _
      rw [InfinitePlace.map_ratCast]
      have small : ‖v.repr (β i : F) j‖ ≤ 1 := by
        rw [← Rat.norm_cast_real, Real.norm_eq_abs, abs_of_nonneg (by exact_mod_cast (box i j).1)]
        exact_mod_cast (box i j).2
      exact (mul_le_of_le_one_left (w.val.nonneg _) small).trans (bound j w)
    _ = (m.totient : ℝ) := by
      have h := finrank_mul_finrank ℚ F K
      rw [IsCyclotomicExtension.Rat.finrank m K] at h
      simpa using congrArg (Nat.cast : ℕ → ℝ) h
    _ ≤ m := by exact_mod_cast Nat.totient_le m

end PrimeFiltration
