import PrimeFiltration.PeriodSquareTrial
import PrimeFiltration.PeriodSquareMapsCost
import PrimeFiltration.PeriodRoundingCapCost
import PrimeFiltration.PeriodFilteredRoundingCenterCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix

variable {Γ : Ctx} {p n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}

private abbrev PathAt (i : Γ.ι) := Path (ν i) (ν i)
private noncomputable abbrev wide (i : Γ.ι) := Enumeration.card (SST (ν i))
private noncomputable abbrev fibre (i : Γ.ι) (a : PathAt (ν := ν) i) := Enumeration.card (SST a.shape)

set_option maxHeartbeats 1900000 in
theorem writtenSquareTrial_feas (cs : ℕ)
    {cells : Γ.ι → List (List ℕ)} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {X : ∀ i, WrittenCovariance (n := n i) (r := wide (ν := ν) i)}
    {G : ∀ i, WrittenSquareMajorants (n i) (fibre (ν := ν) i)}
    {ρ : ∀ i, PathAt (ν := ν) i → ℚ}
    {a : ∀ i, PathAt (ν := ν) i} {χ : ∀ i, WrittenSquareFunctionals (n i) (fibre (ν := ν) i)}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hν : Poly Γ ν)
    (roomBound : PBd Γ fun i => room (δ i) (2*(ν i).cols))
    (hcells : Poly Γ cells) (hx : Poly Γ x) (hX : Poly Γ X)
    (hG : Poly Γ G) (hρ : Poly Γ ρ) (ha : Poly Γ a) (hχ : Poly Γ χ) :
    Feas Γ (fun _ => baseAns cs) fun i => writtenSquareTrial (p i) (cells i) (x i)
      (Enumeration.equiv (SST (ν i))) (fun b => Enumeration.equiv (SST b.shape)) (X i) (G i) (ρ i) (a i) (χ i) := by
  let α := PathAt (ν := ν)
  let Δ := Γ.all α
  let s := fibre (ν := ν)
  let family := Maps.Family.path hν roomBound
  let base := family.base
  let child := family.shape
  let atShape := Flags.of_room (Poly.path_shape hν ha) roomBound fun i => cols_shape_le (a i)
  have hr : PolyU Γ (wide (ν := ν)) := base.enum.enumCard
  have hua : PolyU Γ fun i => s i (a i) := atShape.enum.enumCard
  have hu : PolyU Δ fun q => s q.1 q.2.1 := child.enum.enumCard
  have hT := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hcells)
  have hD := periodSharpRows_poly hp hn hcells
  let U := writtenWeylLattice_poly hn hδ atShape hT hx
  have hE := writtenSharpLatticeBasis_poly hn hua (writtenSharpLatticeRows_poly hn hua hT hD U)
  have H := writtenWeylMetric_poly hn hδ base hT hx.snd
  have cap := writtenRoundingCap_poly hn hr H (hρ.app ha)
  have data := rationalSquareRoundingMaps_poly hν roomBound
  have order : Poly Δ fun q => q.2.1 < a q.1 :=
    ((Poly.path_le hν.weaken ha.weaken Poly.var).not).congr_iff fun _ => not_le
  let e i := Enumeration.equiv (SST (ν i))
  let f (i : Γ.ι) (b : α i) := Enumeration.equiv (SST b.shape)
  let theta (i : Γ.ι) (b : α i) := rationalSquareRoundingTheta b (e i) (f i b)
  let comp (i : Γ.ι) (b : α i) := rationalSquareRoundingComp b (e i) (f i b)
  have hθ : Poly Δ fun q => theta q.1 q.2.1 := data.snd.fst
  have hcomp : Poly Δ fun q => comp q.1 q.2.1 := data.snd.snd
  have hχ' : Poly Δ fun q => χ q.1 q.2.1 := hχ.weaken.app Poly.var
  have index : PolyEnum Γ α := base.path
  have allComp : Poly Γ comp := Poly.lam index hcomp
  have selected : Poly Γ fun i => comp i (a i) := allComp.app ha
  have center : Poly Γ fun i => writtenFilteredCenter Finset.univ (X i) (theta i) (comp i) (χ i) (a i) := by
    apply writtenFilteredCenter_poly (Γ := Γ) (α := α) (n := n) (r := wide (ν := ν)) (s := s)
      (B := fun _ => Finset.univ) (X := X) (L := theta) (P := comp) (χ := χ) (a := a)
      hn hr (Poly.finset_univ index) hX hu hua hθ hχ' selected order
  have GG := hG.app ha
  have lift : Poly Δ fun q => rationalSquareRoundingLift q.2.1 (e q.1) (f q.1 q.2.1) := data.fst
  have lifts := Poly.lam (f := fun i a => rationalSquareRoundingLift a (e i) (f i a)) index lift
  exact writtenLatticeRoundingAlg_feas cs hn hua (hua.un_mul hn) (hr.un_add hr)
    hp hT hE GG.fst GG.snd center (lifts.app ha) cap

end PrimeFiltration.OneField
