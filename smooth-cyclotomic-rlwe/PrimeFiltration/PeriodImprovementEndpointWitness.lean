import PrimeFiltration.PeriodImprovementEndpointTest

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module

variable {n r δ g j p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}
    [IsTotallyReal E] [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1400000 in
/-- The canonical written row passes the endpoint test whenever the
rank-one cut contains a surviving pure witness at the required degree. -/
theorem writtenImprovementEndpointTest_of_witness (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ) (v : Place E)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (G : WrittenCovariance (n := n) (r := r))
    (metric : (calculus U hg j).L.metric.Over (decodeTableauForm θ e G))
    (J : Submodule E (SST ((2*j) • ω δ g) → E))
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (fg : X.FG) {x : ℚ} (hx : 0 < x)
    (decode : X.map (periodReadTableau θ e) =
      ((calculus U hg j).L.intersection J).restrictScalars ℤ)
    (small : finrank E J ≤ 1)
    {u : SST ((2*j) • ω δ g) → E} (uMem : u ∈ J) (uNZ : u ≠ 0)
    (pure : (calculus U hg j).Pure u)
    (deg : Real.log x ≤ 2*(calculus U hg j).L.metric.degree ((calculus U hg j).L.line u).1) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    writtenImprovementEndpointTest (hg := hg) e T G X x = some (writtenImprovementLineRow X) := by
  classical
  intro T
  let C := calculus U hg j
  let read := periodReadTableau θ e
  let y := writtenImprovementLineRow X
  have rank : finrank E (Submodule.span E {u}) = 1 := finrank_span_singleton uNZ
  have span : Submodule.span E {u} = J :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 uMem) (rank ▸ small)
  have Jrank : finrank E J = 1 := span ▸ rank
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have npos : 0 < n := dim ▸ finrank_pos
  have Xrank := periodImprovementRank_eq θ e X (C.L.intersection J) decode
  rw [show moduleRank (C.L.intersection J) = finrank E J from C.L.rk_saturatedCut J, Jrank, one_mul] at Xrank
  obtain ⟨qy,_⟩ := writtenImprovementLineRow_mem X fg (by rw [Xrank]; exact npos)
  have mapped : read y ∈ X.map read := ⟨y,qy,rfl⟩
  rw [decode] at mapped
  have ymem : read y ∈ J := (HermitianLattice.mem_intersection C.L.toHermitianLattice |>.1 mapped).2
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.1 (span.symm ▸ ymem)
  have pure' : C.Pure (read y) := by
    rw [← hc]
    intro a ha
    have id : tensorOfTwo (c • u) (c • u) = c^2 • tensorOfTwo u u := by
      funext v
      simp only [tensorOfTwo_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [id, mulVec_smul, pure a ha, smul_zero]
  apply (writtenImprovementEndpointTest_iff hz pres size U hg v e G metric J X fg hx decode).2
  refine ⟨Jrank,pure',?_⟩
  rw [← span]
  exact deg

end PrimeFiltration.OneField
