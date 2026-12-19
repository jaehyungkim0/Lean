import PrimeFiltration.PeriodModificationCandidate
import PrimeFiltration.PeriodExactCriteria
import QL.Lattice.Slope.PolygonOf

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx Matrix Module NumberField

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 1700000 in
/-- Transport an approximate chain into the modification and compute the
written saturation of every one of its terms in the original lattice. -/
theorem periodModification_chain_transport (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (U : HermitianLattice F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U)
    (S : Submodule (𝓞 F ⧸ periodResiduePrime hp hz F) (U.Residue (periodResiduePrime hp hz F)))
    (B : Matrix (Fin δ) (Fin δ) (Fin n → ℚ))
    (hB : Function.Injective (B.map θ.equivFun.symm).mulVec) :
    let q := periodResiduePrime hp hz F
    let T := periodMultiplicationTable p (fun j => (A j).image ZMod.val)
    let N := U.modif q S
    let V := N.pull (B.map θ.equivFun.symm) hB
    ∀ (W : List (WrittenSaturated θ V)) (ε : ℝ),
      let chain := chainOf WrittenSaturated.read W
      ⊥ ∈ chain → ⊤ ∈ chain →
      (∀ g ≤ δ, V.polygon g ≤ V.polygonOf chain g + ε) →
      ∃ (C : Finset N.Saturated) (out : List (WrittenSaturated θ U)),
        (⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ, N.polygon g ≤ N.polygonOf C g + ε) ∧
        out.map Subtype.val = W.map (fun Y => periodWrittenCandidate p T B x Y.1) ∧
        ∀ y ∈ C, U.saturationOf y.1 ∈ chainOf WrittenSaturated.read out := by
  classical
  intro q T N V W ε chain bot top polygon
  obtain ⟨e,decode⟩ := periodWrittenCandidate_map hp hz pres size U x hx S B hB
  let out (Y : WrittenSaturated θ V) : WrittenSaturated θ U :=
    ⟨periodWrittenCandidate p T B x Y.1, U.saturationOf (e Y.read).1, decode Y⟩
  let C : Finset N.Saturated := chain.map e.toEmb.toEmbedding
  have reads (Y : WrittenSaturated θ V) : (out Y).read = U.saturationOf (e Y.read).1 :=
    (out Y).read_eq _ (decode Y)
  refine ⟨C,W.map out,⟨?_,?_,?_⟩,?_,?_⟩
  · exact e.map_bot ▸ Finset.mem_map_of_mem e.toEmb.toEmbedding bot
  · exact e.map_top ▸ Finset.mem_map_of_mem e.toEmb.toEmbedding top
  · intro g hg
    have bound := polygon g hg
    change V.degree.polygon g ≤ V.degree.polygonOf chain g + ε at bound
    rw [e.polygon_eq, e.polygonOf_eq] at bound
    exact bound
  · simp only [List.map_map]
    rfl
  · intro y hy
    obtain ⟨z,hz',rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨Y,hY,rfl⟩ := mem_chainOf.1 hz'
    exact mem_chainOf.2 ⟨out Y,List.mem_map.2 ⟨Y,hY,rfl⟩,reads Y⟩

end PrimeFiltration.OneField
