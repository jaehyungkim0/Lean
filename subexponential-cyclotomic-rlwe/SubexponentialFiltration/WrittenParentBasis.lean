import SubexponentialFiltration.ClassicalPlaneVector
import PrimeFiltration.PeriodFiltrationRows

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix NumberField Module

theorem writtenParentRows_span {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)}
    (x : WrittenLattice n δ) (enc : IsEncodingOf θ x U) :
    Submodule.span ℤ (Set.range fun i j => θ.equivFun.symm (periodParentRows x i j)) =
      U.carrierModule.restrictScalars ℤ := by
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  have carrier : writtenLatticeCarrier x = Submodule.span ℤ (Set.range (periodParentRows x)) := by
    unfold writtenLatticeCarrier
    apply congrArg (Submodule.span ℤ)
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨finProdFinEquiv i,by simp [periodParentRows]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨finProdFinEquiv.symm i,rfl⟩
  have span := writtenLatticeCarrier_map θ (Equiv.refl _) x U (fun z => enc.2.1 z)
  change Submodule.span ℤ (Set.range (read ∘ periodParentRows x)) = _
  rwa [carrier,Submodule.map_span,← Set.range_comp] at span

/-- The written parent rows give a basis over the integers on every
full encoded carrier. The ordering agrees with the trace-Gram program. -/
theorem writtenParentRows_basis {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)} [U.Full]
    (x : WrittenLattice n δ) (enc : IsEncodingOf θ x U) :
    ∃ b : Basis (Fin (δ*n)) ℤ (U.carrierModule.restrictScalars ℤ),
      ∀ i j, (b i).1 j = θ.equivFun.symm (periodParentRows x i j) := by
  let V := U.carrierModule.restrictScalars ℤ
  let rows : Fin (δ*n) → Fin δ → F := fun i j => θ.equivFun.symm (periodParentRows x i j)
  have span : Submodule.span ℤ (Set.range rows) = V := writtenParentRows_span x enc
  let v (j : Fin (δ*n)) : V := ⟨rows j, span.le (Submodule.subset_span ⟨j,rfl⟩)⟩
  have spans : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro y _
    have elem : y.1 ∈ Submodule.span ℤ (Set.range rows) := span.symm ▸ y.2
    rw [show rows = V.subtype ∘ v from rfl,Set.range_comp,← Submodule.map_span] at elem
    obtain ⟨b,hb,e⟩ := elem
    exact (Subtype.ext e : b = y) ▸ hb
  have dim : Fintype.card (Fin (δ*n)) = finrank ℤ V := by
    change Fintype.card (Fin (δ*n)) = finrank ℤ U.carrierModule
    rw [finrank_int_eq_moduleRank_mul,show moduleRank U.carrierModule = δ from U.rk_fin,
      finrank_eq_card_basis θ,Fintype.card_fin,Fintype.card_fin]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v spans dim,?_⟩
  intro i j
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

end SubexponentialFiltration
