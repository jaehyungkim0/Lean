import PrimeFiltration.PeriodReset
import PrimeFiltration.PeriodIntegers
import PrimeFiltration.BlockLift
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace PrimeFiltration.OneField

open QL Module NumberField

/-- An absolute rational basis contains a relative basis. -/
theorem periodRelativeBasis_exists {F L : Type} [Field F] [Field L]
    [NumberField L] [Algebra ℚ F] [Algebra F L] [IsScalarTower ℚ F L]
    {n : ℕ} (θ : Basis (Fin n) ℚ L) :
    ∃ b : Basis (Fin (finrank F L)) F L, ∀ i, ∃ j, b i = θ j := by
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  have top : Submodule.span F (Set.range θ) = ⊤ := by
    apply top_unique
    intro x _
    rw [← θ.sum_repr x]
    exact Submodule.sum_mem _ fun j _ => by
      rw [← algebraMap_smul F]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  obtain ⟨v,mem,span,indep⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range θ)
  have dim : finrank F (Submodule.span F (Set.range θ)) = finrank F L := by
    rw [top, finrank_top]
  let b := Basis.mk indep (top ▸ span.ge)
  refine ⟨b.reindex (finCongr dim), fun i => ?_⟩
  obtain ⟨j,hj⟩ := mem ((finCongr dim).symm i)
  exact ⟨j,by simpa [b,Basis.reindex_apply] using hj.symm⟩

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {L : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ L} {A : Fin n → Finset (ZMod p)}

theorem periodRelativeBasis_bounds {F : Type} [Field F] [Algebra ℚ F] [Algebra F L]
    [IsScalarTower ℚ F L] (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ L θ A) :
    ∃ b : Basis (Fin (finrank F L)) F L, (∀ i, ∃ j, b i = θ j) ∧
      (∀ i, IsIntegral ℤ (b i)) ∧ ∀ i (w : Place L), |w (b i)| ≤ (p : ℝ) := by
  classical
  obtain ⟨b,hb⟩ := periodRelativeBasis_exists (F := F) θ
  refine ⟨b,hb,?_,?_⟩
  · intro i
    obtain ⟨j,e⟩ := hb i
    rw [e]
    apply (isIntegral_algebraMap_iff (B := K)).mp
    change IsIntegral ℤ (θ j : K)
    rw [pres.2.2.2 j]
    exact IsIntegral.sum _ fun a _ => (hz.isIntegral (Fact.out : p.Prime).pos).pow a.val
  · intro i w
    obtain ⟨j,e⟩ := hb i
    rw [e]
    exact (Finset.single_le_sum (fun i _ => abs_nonneg (w (θ i))) (Finset.mem_univ j)).trans
      (periodRowBound hz pres w)

/-- The absolute period basis has integral entries and its trace dual has
denominators dividing the conductor. -/
theorem periodRelativeBasis_integralDual (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ L θ A) :
    (∀ i, IsIntegral ℤ (θ i)) ∧ ∀ i, IsIntegral ℤ ((p : L) * θ.traceDual i) := by
  refine ⟨fun j => ?_, integralDualSelector hz L θ (integralPeriodCoordinates hz pres)⟩
  apply (isIntegral_algebraMap_iff (B := K)).mp
  change IsIntegral ℤ (θ j : K)
  rw [pres.2.2.2 j]
  exact IsIntegral.sum _ fun a _ => (hz.isIntegral (Fact.out : p.Prime).pos).pow a.val

end PrimeFiltration.OneField
