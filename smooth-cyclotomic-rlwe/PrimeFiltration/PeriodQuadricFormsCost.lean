import PrimeFiltration.PeriodQuadricForms
import PrimeFiltration.PeriodQuadricFlagFunctionalCost

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix

private abbrev QuadricMatrix (n r : ℕ) := Matrix (Fin r) (Fin r) (Fin n → ℚ)

theorem periodWrittenVectorSub_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {A B : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hA : Poly Γ A) (hB : Poly Γ B) :
    Poly Γ fun i => A i - B i := by
  apply Poly.lam (PolyEnum.fin hr)
  apply Poly.lam (PolyEnum.fin hn).weaken
  simp only [Pi.sub_apply]
  exact ((hA.weaken.weaken.app Poly.var.weaken).app Poly.var).rat_sub
    ((hB.weaken.weaken.app Poly.var.weaken).app Poly.var)

theorem periodWrittenFormAdd_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {A B : ∀ i, QuadricMatrix (n i) (r i)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hA : Poly Γ A) (hB : Poly Γ B) :
    Poly Γ fun i => A i + B i := by
  let er := PolyEnum.fin hr
  let en := PolyEnum.fin hn
  let Δ := ((Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)).all fun q => Fin (n q.1.1)
  have i : Poly Δ fun q => q.1.1.2.1 := Poly.var.weaken.weaken
  have j : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have t : Poly Δ fun q => q.2.1 := Poly.var
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam en.weaken.weaken
  simp only [Matrix.add_apply, Pi.add_apply]
  exact (((hA.weaken.weaken.weaken.app i).app j).app t).rat_add
    (((hB.weaken.weaken.weaken.app i).app j).app t)

theorem periodWrittenFormSub_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {A B : ∀ i, QuadricMatrix (n i) (r i)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hA : Poly Γ A) (hB : Poly Γ B) :
    Poly Γ fun i => A i - B i := by
  apply Poly.lam (PolyEnum.fin hr)
  exact periodWrittenVectorSub_poly hn.weaken hr.weaken (hA.weaken.app Poly.var) (hB.weaken.app Poly.var)

theorem periodWrittenFormTensor_poly {Γ : Ctx} {n u : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {H : ∀ i, QuadricMatrix (n i) (u i)}
    (hu : PolyU Γ u) (hT : Poly Γ T) (hH : Poly Γ H) :
    Poly Γ fun i (a b : Fin (u i*u i)) =>
      let x := finProdFinEquiv.symm a
      let y := finProdFinEquiv.symm b
      periodProduct (T i) (H i x.1 y.1) (H i x.2 y.2) := by
  let eu := PolyEnum.fin (hu.un_mul hu)
  apply Poly.lam eu
  apply Poly.lam eu.weaken
  let Δ := (Γ.all fun i => Fin (u i*u i)).all fun q => Fin (u q.1*u q.1)
  have a : Poly Δ fun q => finProdFinEquiv.symm q.1.2.1 :=
    hu.toPoly.weaken.weaken.fin_prodEquiv_symm Poly.var.weaken
  have b : Poly Δ fun q => finProdFinEquiv.symm q.2.1 :=
    hu.toPoly.weaken.weaken.fin_prodEquiv_symm Poly.var
  exact periodProduct_poly hT.weaken.weaken ((hH.weaken.weaken.app a.fst).app b.fst)
    ((hH.weaken.weaken.app a.snd).app b.snd)

set_option maxHeartbeats 1250000 in
theorem writtenQuadricForms_poly {Γ : Ctx} {n δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i))
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {I : Γ.ι → ℚ}
    {B : ∀ i, QuadricMatrix (n i) (Enumeration.card (SST (j i • ω (δ i) (g i))))}
    {χ : ∀ i, Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*j i))
    (hT : Poly Γ T) (hB : Poly Γ B) (hI : Poly Γ I) (hχ : Poly Γ χ) :
    Poly Γ fun i => writtenQuadricForms (T i) (B i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i)))) (I i) (χ i) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let upper := (Flags.power hδ hg' hm.toPoly roomBound fun _ => le_rfl).enum
  let lower := (Flags.power hδ hg' hj.toPoly roomBound fun _ => by omega).enum
  let r i := Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))
  let u i := Enumeration.card (SST (j i • ω (δ i) (g i)))
  have hr : PolyU Γ r := upper.enumCard
  have hu : PolyU Γ u := lower.enumCard
  let er := PolyEnum.fin hr
  let eu := PolyEnum.fin (hu.un_mul hu)
  have incl := writtenTableauInclusion_poly hδ hg' hj roomBound
  have L := rationalTableauFlagLift_poly hg hδ hg' hj roomBound
  have base := writtenTableauPsiZero_poly hn hr hu incl hB
  have norm := periodRationalVectorScale_poly hn hr hχ ((Poly.const (1 : ℚ)).rat_div hI)
  have d := periodWrittenVectorSub_poly hn hr norm base
  have H := periodWrittenFormAdd_poly hn hu hB (periodRoundingLift_poly hn hr hu L d)
  have G := periodWrittenFormTensor_poly hu hT H
  have addr : Poly (Γ.all fun i => Fin (u i*u i)) fun q => finProdFinEquiv.symm q.2.1 :=
    hu.toPoly.weaken.fin_prodEquiv_symm Poly.var
  have pull := Poly.submatrix (e := fun _ => ⇑finProdFinEquiv.symm) (e' := fun _ => id)
    eu er incl addr Poly.var
  have quad := periodRationalPullback_poly (PolyEnum.fin hn) eu er G pull pull
  refine quad.mk ?_
  apply Poly.lam er
  apply Poly.lam er.weaken
  let Δ := (Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)
  have a : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have b : Poly Δ fun q => q.2.1 := Poly.var
  exact periodProduct_poly hT.weaken.weaken (norm.weaken.weaken.app a) (norm.weaken.weaken.app b)

end PrimeFiltration.OneField
