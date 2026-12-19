import PrimeFiltration.PeriodImprovementPlaneForm
import QL.NumberField.Ideal.Basis
import QL.Data.ZModule.Basis

namespace PrimeFiltration.OneField

open QL Matrix NumberField Module

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

theorem periodIntegerBasis_isIdealBasis (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) : NumberFields.IsIdealBasis (1 : FractionalIdealOf E) θ := by
  refine NumberFields.isIdealBasis_of_span one_ne_zero θ.linearIndependent ?_
  ext x
  change x ∈ Submodule.span ℤ (Set.range θ) ↔ x ∈ (1 : FractionalIdealOf E)
  rw [← isIntegral_iff_mem_one, periodIntegralExpansion hz pres, Submodule.mem_span_range_iff_exists_fun]
  simp only [← Int.cast_smul_eq_zsmul ℚ]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,hc,?_⟩
    intro b hb
    funext k
    exact_mod_cast (congrFun (θ.repr_sum_self fun a => (b a : ℚ)) k).symm.trans
      ((congrArg (fun x => θ.repr x k) (hb.trans hc.symm)).trans
        (congrFun (θ.repr_sum_self fun a => (c a : ℚ)) k))
  · rintro ⟨c,hc,_⟩
    exact ⟨c,hc⟩

/-- The determinant of a written coordinate basis gives the absolute norm of
the decoded fractional ideal. -/
theorem periodGroupDet_absNorm (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (X : Submodule ℤ (Fin n → ℚ)) (fg : X.FG)
    {I : FractionalIdealOf E} (nz : I ≠ 0)
    (eq : X.map (θ.equivFun.symm.restrictScalars ℤ).toLinearMap = NumberFields.grp I) :
    |(Matrix.of (rankBasis n X)).det| = FractionalIdeal.absNorm I := by
  let read := θ.equivFun.symm
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have rank : finrank ℤ X = n := by
    rw [← (read.restrictScalars ℤ).finrank_map_eq X, eq]
    change finrank ℤ I = n
    exact (fractionalIdeal_rank E (Units.mk0 I nz)).trans ((RingOfIntegers.rank E).trans dim)
  let rows := rankBasis n X
  let c := read ∘ rows
  have indep : LinearIndependent ℚ rows :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 (linearIndependent_rankBasis fg rank)
  have spans : Submodule.span ℤ (Set.range c) = NumberFields.grp I := by
    change Submodule.span ℤ (Set.range ((read.restrictScalars ℤ).toLinearMap ∘ rows)) = _
    rw [Set.range_comp, ← Submodule.map_span, span_rankBasis fg rank.le, eq]
  have b := NumberFields.isIdealBasis_of_span nz (indep.map' read.toLinearMap
    (LinearMap.ker_eq_bot.2 read.injective)) spans
  rw [b.absNorm_eq (periodIntegerBasis_isIdealBasis hz pres), Basis.det_apply]
  have mat : θ.toMatrix c = (Matrix.of rows)ᵀ := by
    apply Matrix.ext
    intro i j
    change θ.repr (read (rows j)) i = rows j i
    exact congrFun (θ.equivFun.apply_symm_apply (rows j)) i
  change |(Matrix.of rows).det| = |(θ.toMatrix c).det|
  rw [mat, Matrix.det_transpose]

end PrimeFiltration.OneField
