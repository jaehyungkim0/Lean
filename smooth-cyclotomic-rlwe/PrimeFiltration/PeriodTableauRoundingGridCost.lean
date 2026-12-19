import PrimeFiltration.PeriodTableauRoundingGrid
import PrimeFiltration.PeriodRoundingCapCost
import PrimeFiltration.PeriodFilteredRoundingMapsCost

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Square QL.Shape QL.Maps Matrix

set_option maxHeartbeats 1500000 in
/-- Compute the fixed grid for each intrinsic shape. Its parameters may
be large in value but have polynomial encoded size. -/
theorem writtenTableauRoundingGrid_poly {Γ : Ctx} {p n δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) {cells : Γ.ι → List (List ℕ)}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {ρ : ∀ i, AlphaEven (hg i) (2*j i) → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hcells : Poly Γ cells) (hx : Poly Γ x) (hρ : Poly Γ ρ) :
    let Δ := Γ.all fun i => AlphaEven (hg i) (2*j i)
    Poly Δ fun q => writtenTableauRoundingGrid (p q.1) (cells q.1) (x q.1)
      (Enumeration.equiv (SST ((2*j q.1) • ω (δ q.1) (g q.1))))
      (fun b => Enumeration.equiv (SST b.1.nu)) (ρ q.1) q.2.1 := by
  let Δ := Γ.all fun i => AlphaEven (hg i) (2*j i)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let child := Flags.nu (hg := fun q : Δ.ι => hg q.1) hg'.weaken hm.weaken roomBound.weaken
    (show Poly Δ fun q => q.2.1.1 from Poly.var.val)
  let base := Flags.power hδ hg' hm.toPoly (roomBound.of_le fun i => room_mono (δ i) (by omega)) (fun _ => le_rfl)
  have width : PolyU Δ fun q => Enumeration.card (SST ((2*j q.1) • ω (δ q.1) (g q.1))) :=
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
  have L := (rationalTableauRoundingMaps_poly hg hδ hg' hj roomBound).fst
  exact (periodLatticeAnswerMatrix_poly localN childRank (childRank.un_mul localN) T.weaken E).matrix_den.mk
    (writtenRoundingErrorEnvelope_poly localN childRank (width.un_add width) T.weaken D.weaken L cap)

end PrimeFiltration.OneField
