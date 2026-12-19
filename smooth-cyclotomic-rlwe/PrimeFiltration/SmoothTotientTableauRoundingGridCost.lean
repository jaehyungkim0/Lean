import PrimeFiltration.SmoothTotientTableauRoundingGrid
import PrimeFiltration.PeriodRoundingCapCost
import PrimeFiltration.PeriodFilteredRoundingMapsCost

namespace PrimeFiltration
open QL QL.P01 QL.Square QL.Shape QL.Maps Matrix OneField

set_option maxHeartbeats 1500000 in
/-- Compute the fixed grid for each intrinsic shape. Its parameters may
be large in value but have polynomial encoded size. -/
theorem smoothTableauRoundingGrid_poly {Γ : Ctx} {n δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {ρ : ∀ i, AlphaEven (hg i) (2*j i) → ℚ}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hρ : Poly Γ ρ) :
    let Δ := Γ.all fun i => AlphaEven (hg i) (2*j i)
    Poly Δ fun q => smoothTableauRoundingGrid (T q.1) (one q.1) (x q.1)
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
  have D := primePowerSharpRows_poly hn hT
  have written := tableWrittenWeylLattice_poly localN hδ.weaken child hT.weaken ho.weaken hx.weaken
  have E := writtenSharpLatticeBasis_poly localN childRank
    (writtenSharpLatticeRows_poly localN childRank hT.weaken D.weaken written)
  have cap := writtenRoundingCap_poly localN width (tableWrittenWeylMetric_poly hn hδ base hT ho hx.snd).weaken
    (hρ.weaken.app Poly.var)
  have L := (rationalTableauRoundingMaps_poly hg hδ hg' hj roomBound).fst
  exact (tableLatticeAnswerMatrix_poly localN childRank (childRank.un_mul localN) hT.weaken E).matrix_den.mk
    (tableRoundingErrorEnvelope_poly localN childRank (width.un_add width) hT.weaken ho.weaken L cap)

end PrimeFiltration
