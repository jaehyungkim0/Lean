import PrimeFiltration.PeriodQuadricFlagFunctional
import PrimeFiltration.PeriodTableauRoundingTrialCost

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix

theorem rationalTableauFlagLift_poly {Γ : Ctx} {δ g j : Γ.ι → ℕ} 
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*j i)) :
    Poly Γ fun i => rationalTableauFlagLift
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i)))) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let upper := (Flags.power hδ hg' hm.toPoly roomBound fun _ => le_rfl).enum
  let lower := (Flags.power hδ hg' hj.toPoly roomBound fun _ => by omega).enum
  let r i := Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))
  let u i := Enumeration.card (SST (j i • ω (δ i) (g i)))
  let er := PolyEnum.fin upper.enumCard
  let eu := PolyEnum.fin lower.enumCard
  have e := periodEnumerationEquiv_poly upper
  have f := periodEnumerationEquiv_poly lower
  have raw := Poly.ssMap_projSq hδ hg' hj roomBound hg
  apply Poly.lam eu
  apply Poly.lam eu.weaken
  apply Poly.lam er.weaken.weaken
  let Δ := ((Γ.all fun i => Fin (u i)).all fun q => Fin (u q.1)).all fun q => Fin (r q.1.1)
  have i : Poly Δ fun q => q.1.1.2.1 := Poly.var.weaken.weaken
  have l : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have a : Poly Δ fun q => q.2.1 := Poly.var
  let row := e.weaken.weaken.weaken.app a
  let col := (f.weaken.weaken.weaken.app i).mk (f.weaken.weaken.weaken.app l)
  exact (raw.weaken.weaken.weaken.app row).app col

theorem periodRationalVectorScale_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {x : ∀ i, Fin (r i) → Fin (n i) → ℚ} {s : Γ.ι → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hx : Poly Γ x) (hs : Poly Γ s) :
    Poly Γ fun i => s i • x i := by
  apply Poly.lam (PolyEnum.fin hr)
  apply Poly.lam (PolyEnum.fin hn).weaken
  simp only [Pi.smul_apply, smul_eq_mul]
  exact hs.weaken.weaken.rat_mul ((hx.weaken.weaken.app Poly.var.weaken).app Poly.var)

theorem periodRationalFormScale_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {x : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)} {s : Γ.ι → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hx : Poly Γ x) (hs : Poly Γ s) :
    Poly Γ fun i => s i • x i := by
  apply Poly.lam (PolyEnum.fin hr)
  exact periodRationalVectorScale_poly hn.weaken hr.weaken (hx.weaken.app Poly.var) hs.weaken

variable {Γ : Ctx} {p n δ g j : Γ.ι → ℕ}
private noncomputable abbrev upperWidth (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

set_option maxHeartbeats 1300000 in
theorem writtenQuadricFlagFunctional_feas (cs : ℕ)
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) {cells : Γ.ι → List (List ℕ)}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {I : Γ.ι → ℚ}
    {a₀ G : ∀ i, Matrix (Fin (upperWidth (δ := δ) (g := g) (j := j) i))
      (Fin (upperWidth (δ := δ) (g := g) (j := j) i)) (Fin (n i) → ℚ)}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*j i))
    (hCells : Poly Γ cells) (hx : Poly Γ x) (hI : Poly Γ I) (ha₀ : Poly Γ a₀) (hG : Poly Γ G) :
    Feas Γ (fun _ => baseAns cs) fun i => writtenQuadricFlagFunctional (p i) (cells i) (x i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i)))) (I i) (a₀ i) (G i) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let upper := Flags.power hδ hg' hm.toPoly roomBound fun _ => le_rfl
  let lower := Flags.power hδ hg' hj.toPoly roomBound fun _ => by omega
  have hr := upper.enum.enumCard
  have hu := lower.enum.enumCard
  have T := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have D := periodSharpRows_poly hp hn hCells
  have W := writtenWeylLattice_poly hn hδ upper T hx
  have E := writtenSharpLatticeBasis_poly hn hr (writtenSharpLatticeRows_poly hn hr T D W)
  have H := writtenWeylMetric_poly hn hδ lower T hx.snd
  have inc := writtenTableauInclusion_poly hδ hg' hj roomBound
  have ψ := writtenTableauPsiZero_poly hn hr hu inc H
  have c := periodRationalVectorScale_poly hn hr ψ hI
  have L := rationalTableauFlagLift_poly hg hδ hg' hj roomBound
  have cap := periodRationalFormScale_poly hn hu H (hI.rat_div (Poly.const 4))
  exact writtenLatticeRoundingAlg_feas cs hn hr (hr.un_mul hn) hu hp T E ha₀ hG c L cap

end PrimeFiltration.OneField
