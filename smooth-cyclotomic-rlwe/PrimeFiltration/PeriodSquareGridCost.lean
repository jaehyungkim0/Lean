import PrimeFiltration.PeriodSquareGrid
import PrimeFiltration.PeriodRoundingCapCost
import PrimeFiltration.PeriodSquareMapsCost

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Square QL.Shape QL.Maps Matrix

set_option maxHeartbeats 1500000 in
/-- Compute the fixed grid for each intrinsic shape. Its parameters may
be large in value but have polynomial encoded size. -/
theorem writtenSquareGrid_poly {Γ : Ctx} {p n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {cells : Γ.ι → List (List ℕ)}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {ρ : ∀ i, Path (ν i) (ν i) → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hν : Poly Γ ν)
    (roomBound : PBd Γ fun i => room (δ i) (2*(ν i).cols))
    (hcells : Poly Γ cells) (hx : Poly Γ x) (hρ : Poly Γ ρ) :
    let Δ := Γ.all fun i => Path (ν i) (ν i)
    Poly Δ fun q => writtenSquareGrid (p q.1) (cells q.1) (x q.1)
      (Enumeration.equiv (SST (ν q.1)))
      (fun b => Enumeration.equiv (SST b.shape)) (ρ q.1) q.2.1 := by
  let Δ := Γ.all fun i => Path (ν i) (ν i)
  let family := Maps.Family.path hν roomBound
  let child := family.shape
  let base := family.base
  have width : PolyU Δ fun q => Enumeration.card (SST (ν q.1)) :=
    base.enum.enumCard.weaken
  have childRank := child.enum.enumCard
  have localN : PolyU Δ fun q => n q.1 := hn.weaken
  have T := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hcells)
  have D := periodSharpRows_poly hp hn hcells
  have written := writtenWeylLattice_poly localN hδ.weaken child T.weaken hx.weaken
  have E := writtenSharpLatticeBasis_poly localN childRank
    (writtenSharpLatticeRows_poly localN childRank T.weaken D.weaken written)
  have cap := writtenRoundingCap_poly localN width (writtenWeylMetric_poly hn hδ base T hx.snd).weaken
    (hρ.weaken.app Poly.var)
  have L := (rationalSquareRoundingMaps_poly hν roomBound).fst
  exact (periodLatticeAnswerMatrix_poly localN childRank (childRank.un_mul localN) T.weaken E).matrix_den.mk
    (writtenRoundingErrorEnvelope_poly localN childRank (width.un_add width) T.weaken D.weaken L cap)

end PrimeFiltration.OneField
