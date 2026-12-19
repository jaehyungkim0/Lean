import PrimeFiltration.PeriodImprovementLineSpec
import PrimeFiltration.PeriodImprovementCutTransport

namespace PrimeFiltration.OneField

open QL QL.Descent Matrix NumberField Module

variable {E I U V α : Type} {τ : α → Type}
    [Field E] [NumberField E] [Fintype I] [Fintype U] [Fintype V]
    [Fintype α] [LinearOrder α] [OrderBot α] [DecidableEq I] [DecidableEq U]
    [∀ a, Fintype (τ a)] {C : Calculus E I U V α τ}

/-- A surviving positive witness spans any cut state of dimension at most
one that contains it. Purity and degree then recover a sublattice of the
original rank and at the required threshold. -/
theorem periodImprovementEndpoint_spec (valid : C.Valid)
    {J : Submodule E (I → E)} {y : I → E} (nonzero : y ≠ 0) (mem : y ∈ J)
    (small : finrank E J ≤ 1) (pure : C.Pure y) {κ : ℝ}
    (degree : κ ≤ 2*C.L.metric.degree (C.L.line y).1) :
    finrank E J = 1 ∧ J = Submodule.span E {y} ∧
      moduleRank (C.sub J).1 = C.g ∧
      κ ≤ 2*((2*C.j : ℕ) : ℝ) * C.U.metric.degree (C.sub J).1 := by
  have rank : finrank E (Submodule.span E {y}) = 1 := finrank_span_singleton nonzero
  have span : Submodule.span E {y} = J :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 mem) (rank ▸ small)
  subst J
  obtain ⟨hRank,hDegree⟩ := valid.sub_spec y nonzero (valid.flag_of_pure y nonzero pure)
  exact ⟨rank,rfl,hRank,degree.trans_eq (by rw [hDegree]; ring)⟩

end PrimeFiltration.OneField
