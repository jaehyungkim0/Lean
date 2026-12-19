import PrimeFiltration.PeriodTowerResolve
import PrimeFiltration.PeriodTowerProper
import PrimeFiltration.PeriodRelativePlaneRecodeCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.RankTwo Matrix Module NumberField

/-- Polynomial work to resolve the exact written first-term test and
write the selected reply from the terminal child state. -/
theorem periodTowerResolve_poly {Γ : Ctx} {p n m d : Γ.ι → ℕ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {F : ∀ i, IntermediateField ℚ (K i)}
    {α : ∀ i, Basis (Fin (n i)) ℚ (F i)} {U : ∀ i, HermitianLattice (F i) (Fin (2*d i))}
    {low : ∀ i, Fin (n i) → Finset ℕ} {up : ∀ i, Fin (m i) → Finset ℕ}
    {x : Γ.ι → ℚ} {ids : ∀ i, Fin (d i) → Fin (m i)}
    {lattice : ∀ i, WrittenLattice (n i) (2*d i)}
    {R H : ∀ i, Matrix (Fin (2*d i)) (Fin (2*d i)) (Fin (n i) → ℚ)}
    {W : ∀ i, List (WrittenSaturated (α i) (U i))}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d)
    (hlo : Poly Γ low) (hup : Poly Γ up) (hx : Poly Γ x) (hi : Poly Γ ids)
    (hLat : Poly Γ lattice) (hR : Poly Γ R) (hH : Poly Γ H) (hW : Poly Γ W) :
    Poly Γ fun i => periodTowerResolve (α := α i) (U := U i) (p i) (low i) (up i) (x i) (ids i) (lattice i) (R i) (H i) (W i) := by
  have hT := periodMultiplicationTable_poly hp hup
  have hU := periodMultiplicationTable_poly hp hlo
  have hE := periodInclusionMatrix_poly hp hlo hup
  have rows := periodRelativeBlocks_poly hn hm hT hE
  have read := periodRelativeFrame_poly hn hm hd rows hi
  have write := periodRelativeFrameInv_poly hn hm hd rows hi
  have hc : Poly Γ (fun i a => (up i a).card) :=
    Poly.lam (PolyEnum.fin hm) (hup.weaken.app Poly.var).finset_card_nat
  let r := (Poly.un_const 2).un_mul hd
  unfold periodTowerResolve
  apply Poly.option_map (periodTowerFirstTerm_poly hn.toPoly hW)
  let Δ := Γ.ext (fun i => WrittenSaturated (α i) (U i)) (fun i y => periodTowerFirstTerm (W i) = some y)
  have group : Poly Δ (fun i => i.2.1.1) := Poly.var.val
  have point := writtenDegreePoint_poly hn.weaken r.weaken hU.weaken hLat.snd.weaken group
  have rank : PolyU Δ (fun i => (writtenDegreePoint (periodMultiplicationTable (p i.1) (low i.1))
      (lattice i.1).2 i.2.1.1).1) :=
    PolyU.of_bd point.fst (group.un_zrank.bd.of_le fun _ => Nat.div_le_self ..)
  let line (i : Δ.ι) : WrittenPlaneReply (m i.1) :=
    .inr (periodTowerLineWrite (periodMultiplicationTable (p i.1) (up i.1))
      (periodMultiplicationTable (p i.1) (low i.1))
      (periodRelativeFrame (periodRelativeBlocks (periodMultiplicationTable (p i.1) (up i.1))
        (periodInclusionMatrix (p i.1) (low i.1) (up i.1))) (ids i.1))
      (R i.1) i.2.1.1)
  have hline : Poly Δ line :=
    (periodTowerLineWrite_poly hn.weaken hd.weaken hT.weaken hU.weaken read.weaken hR.weaken group).inr
  let form (i : Γ.ι) : WrittenPlaneReply (m i) :=
    .inl (periodTowerFormWrite (periodMultiplicationTable (p i) (up i))
      (periodMultiplicationTable (p i) (low i))
      (periodInclusionMatrix (p i) (low i) (up i))
      (periodRelativeFrameInv (periodRelativeBlocks (periodMultiplicationTable (p i) (up i))
        (periodInclusionMatrix (p i) (low i) (up i))) (ids i)) (fun j => (up i j).card) (R i) (H i))
  have hform : Poly Γ form := (periodTowerFormWrite_poly hn hm hd hT hU hE write hc hR hH).inl
  exact Poly.ite' ((periodTowerHighTest_poly hp.weaken hn.weaken hx.weaken point rank).eq (Poly.const true))
    hline hform.weaken

end PrimeFiltration.OneField
