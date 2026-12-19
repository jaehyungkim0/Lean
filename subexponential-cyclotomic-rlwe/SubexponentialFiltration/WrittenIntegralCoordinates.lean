import SubexponentialFiltration.ChartIntersection
import QL.LinAlg.Canonical.Solve

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField NumberField Module Matrix

/-- Express a written sublattice in the integer coordinates of the
supplied written parent basis. -/
noncomputable def writtenIntegralCoordinates {n : ℕ} (x : WrittenLattice n 2)
    (Y : Submodule ℤ (Fin 2 → Fin n → ℚ)) : Submodule ℤ (Fin (2*n) → ℤ) :=
  Submodule.span ℤ (Set.range fun i : Fin (2*n) =>
    intSolve (periodParentRows x) (rankBasis (2*n) Y i))

set_option maxHeartbeats 2800000 in
theorem writtenIntegralCoordinates_spec {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {M : HermitianLattice F (Fin 2)}
    (x : WrittenLattice n 2) (hx : IsEncodingOf θ x M)
    (b : Basis (Fin (2*n)) ℤ (M.carrierModule.restrictScalars ℤ))
    (hb : ∀ i j, (b i).1 j = θ.equivFun.symm (periodParentRows x i j))
    (Y : Submodule ℤ (Fin 2 → Fin n → ℚ)) (sub : Y ≤ writtenLatticeCarrier x)
    (z : Fin (2*n) → ℤ) :
    z ∈ writtenIntegralCoordinates x Y ↔
      (b.equivFun.symm z).1 ∈ Y.map (periodReadTableau θ (Equiv.refl _)) := by
  classical
  let read := periodReadTableau θ (Equiv.refl (Fin 2))
  let ofInt := (M.carrierModule.restrictScalars ℤ).subtype.comp b.equivFun.symm.toLinearMap
  have parent : writtenLatticeCarrier x = Submodule.span ℤ (Set.range (periodParentRows x)) := by
    unfold writtenLatticeCarrier
    apply congrArg (Submodule.span ℤ)
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨finProdFinEquiv i,by simp [periodParentRows]⟩
    · rintro ⟨i,rfl⟩
      exact ⟨finProdFinEquiv.symm i,rfl⟩
  have fg := (writtenLatticeCarrier_fg x).of_le sub
  have finite : Module.Finite ℤ (M.carrierModule.restrictScalars ℤ) := Module.Finite.of_basis b
  have bound : finrank ℤ Y ≤ 2*n := by
    have rd := periodReadTableau_injective θ (Equiv.refl (Fin 2))
    have p := writtenLatticeCarrier_map θ (Equiv.refl _) x M (fun w => hx.2.1 w)
    rw [(Submodule.equivMapOfInjective read rd Y).finrank_eq]
    exact (Submodule.finrank_mono (p ▸ Submodule.map_mono sub)).trans_eq (finrank_eq_card_basis b |>.trans (Fintype.card_fin _))
  let rows := rankBasis (2*n) Y
  let c i := intSolve (periodParentRows x) (rows i)
  have cb (i : Fin (2*n)) : ofInt (c i) = read (rows i) := by
    have mem : rows i ∈ Submodule.span ℤ (Set.range (periodParentRows x)) :=
      parent ▸ sub (rankBasis_mem fg i)
    have eq := congrArg read (latticePoint_intSolve mem)
    change ofInt (c i) = _
    rw [← eq]
    change (b.equivFun.symm (c i)).1 = _
    rw [Basis.equivFun_symm_apply,latticePoint_apply,map_sum]
    simp only [AddSubmonoidClass.coe_finsetSum,map_zsmul,SetLike.val_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact funext (hb j)
  have map : (writtenIntegralCoordinates x Y).map ofInt = Y.map read := by
    unfold writtenIntegralCoordinates
    rw [Submodule.map_span,← Set.range_comp,show ofInt ∘ c = read ∘ rows from funext cb,
      Set.range_comp,← Submodule.map_span,span_rankBasis fg bound]
  change z ∈ _ ↔ ofInt z ∈ _
  rw [← map]
  constructor
  · exact Submodule.mem_map_of_mem
  · rintro ⟨y,hy,eq⟩
    have inj : Function.Injective ofInt := Subtype.val_injective.comp b.equivFun.symm.injective
    exact (inj eq) ▸ hy

end SubexponentialFiltration
