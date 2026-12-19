import PrimeFiltration.SmoothTotientTableauRoundingGrid
import PrimeFiltration.PeriodRoundingCapCost
import PrimeFiltration.PeriodFilteredRoundingCenterCost

namespace PrimeFiltration
open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix OneField

variable {Γ : Ctx} {p n δ g j : Γ.ι → ℕ}
  {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}

private abbrev WAlpha (i : Γ.ι) := AlphaEven (hg i) (2*j i)
private noncomputable abbrev wide (i : Γ.ι) := Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))
private noncomputable abbrev fibre (i : Γ.ι) (a : WAlpha (j := j) (hg := hg) i) := Enumeration.card (SST a.1.nu)

set_option maxHeartbeats 2400000 in
/-- Polynomial oracle-model feasibility of an actual written tableau
attempt, including constructing its running center and all query data. -/
theorem smoothTableauRoundingTrial_feas (cs : ℕ)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {B : ∀ i, Finset (WAlpha (j := j) (hg := hg) i)}
    {X : ∀ i, Matrix (Fin (wide (δ := δ) (g := g) (j := j) i)) (Fin (wide (δ := δ) (g := g) (j := j) i)) (Fin (n i) → ℚ)}
    {G : ∀ i, WrittenTableauMajorants (n i) (fibre (j := j) (hg := hg) i)}
    {ρ : ∀ i, WAlpha (j := j) (hg := hg) i → ℚ}
    {a : ∀ i, WAlpha (j := j) (hg := hg) i} {χ : ∀ i, WrittenTableauFunctionals (n i) (fibre (j := j) (hg := hg) i)}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hB : Poly Γ B) (hX : Poly Γ X)
    (hG : Poly Γ G) (hρ : Poly Γ ρ) (ha : Poly Γ a) (hχ : Poly Γ χ) :
    Feas Γ (fun _ => baseAns cs) fun i => smoothTableauRoundingTrial (p i) (T i) (one i) (x i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (fun b => Enumeration.equiv (SST b.1.nu))
      (B i) (X i) (G i) (ρ i) (a i) (χ i) := by
  let α := WAlpha (j := j) (hg := hg)
  let Δ := Γ.all α
  let s := fibre (j := j) (hg := hg)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let family := Maps.Family.alpha (hg := hg) hδ hg' hm roomBound
  let child := Flags.nu (hg := fun q : Δ.ι => hg q.1) hg'.weaken hm.weaken roomBound.weaken
    (show Poly Δ fun q => q.2.1.1 from Poly.var.val)
  let atShape := Flags.nu (hg := hg) hg' hm roomBound ha.val
  let base := family.base
  have hr : PolyU Γ (wide (δ := δ) (g := g) (j := j)) := base.enum.enumCard
  have hua : PolyU Γ fun i => s i (a i) := atShape.enum.enumCard
  have hu : PolyU Δ fun q => s q.1 q.2.1 := child.enum.enumCard
  have hD := primePowerSharpRows_poly hn hT
  let U := tableWrittenWeylLattice_poly hn hδ atShape hT ho hx
  have hE := writtenSharpLatticeBasis_poly hn hua (writtenSharpLatticeRows_poly hn hua hT hD U)
  have H := tableWrittenWeylMetric_poly hn hδ base hT ho hx.snd
  have cap := writtenRoundingCap_poly hn hr H (hρ.app ha)
  have data := rationalTableauRoundingMaps_poly hg hδ hg' hj roomBound
  have order : Poly Δ fun q => q.2.1 < a q.1 :=
    ((((PolyLe.alphaEven (hg := hg) hδ hg' hm roomBound).weaken.app ha.weaken).app Poly.var).not).congr_iff
      fun _ => not_le
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f (i : Γ.ι) (b : α i) := Enumeration.equiv (SST b.1.nu)
  let theta (i : Γ.ι) (b : α i) := rationalTableauRoundingTheta b (e i) (f i b)
  let comp (i : Γ.ι) (b : α i) := rationalTableauRoundingComp b (e i) (f i b)
  have hθ : Poly Δ fun q => theta q.1 q.2.1 := data.snd.fst
  have hcomp : Poly Δ fun q => comp q.1 q.2.1 := data.snd.snd
  have hχ' : Poly Δ fun q => χ q.1 q.2.1 := hχ.weaken.app Poly.var
  have index : PolyEnum Γ α := PolyEnum.alphaEven (hg := hg) hδ hg' hm roomBound
  have allComp : Poly Γ comp := Poly.lam index hcomp
  have selected : Poly Γ fun i => comp i (a i) := allComp.app ha
  have center : Poly Γ fun i => writtenFilteredCenter (B i) (X i) (theta i) (comp i) (χ i) (a i) := by
    apply writtenFilteredCenter_poly (Γ := Γ) (α := α) (n := n)
      (r := wide (δ := δ) (g := g) (j := j)) (s := s) (B := B) (X := X)
      (L := theta) (P := comp) (χ := χ) (a := a) hn hr hB hX hu hua hθ hχ' selected order
  have GG := hG.app ha
  have lift : Poly Δ fun q => rationalTableauRoundingLift q.2.1 (e q.1) (f q.1 q.2.1) := data.fst
  have lifts := Poly.lam (f := fun i a => rationalTableauRoundingLift a (e i) (f i a)) index lift
  exact smoothLatticeRoundingAlg_feas cs hn hua (hua.un_mul hn) (hr.un_add hr)
    hp hT hE GG.fst GG.snd center (lifts.app ha) cap

end PrimeFiltration
