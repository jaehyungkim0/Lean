import PrimeFiltration.PeriodFilteredRoundingMaps
import PrimeFiltration.PeriodCalculusMapsCost

namespace PrimeFiltration.OneField
open QL QL.Shape QL.Square QL.Maps Matrix

set_option maxHeartbeats 1800000 in
/-- Compute the three rational coefficient matrices on the two numbered
tableau bases. The bound uses the usual tableau enumeration room. -/
theorem numberedTableauRoundingMatrices_poly {Γ : Ctx} {δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i))) :
    let Δ := Γ.all fun i => AlphaEven (hg i) (2*j i)
    Poly Δ fun p =>
      let e := Enumeration.equiv (SST ((2*j p.1) • ω (δ p.1) (g p.1)))
      let f := Enumeration.equiv (SST p.2.1.1.nu)
      let R := ssMap p.2.1.1.R
      let V := (varpiZ Alpha.R p.2.1.1).map (Int.cast : ℤ → ℚ)
      let pair := Prod.map e e
      (R.submatrix f pair, (R * V).submatrix f pair, (compMat p.2.1.1.R).submatrix pair f) := by
  let Δ := Γ.all fun i => AlphaEven (hg i) (2*j i)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let fam := Maps.Family.alpha (hg := hg) hδ hg' hm roomBound
  let mem : Δ.Le (Γ.all fun i => Alpha (hg i) (2*j i)) (fun p => ⟨p.1,p.2.1.1,trivial⟩) :=
    Ctx.Le.even
  have base : PolyEnum Δ fun p => SST ((2*j p.1) • ω (δ p.1) (g p.1)) := fam.base.enum.weaken
  let child := (fam.shape.le mem).enum
  let ei := PolyEnum.fin base.enumCard
  let fi := PolyEnum.fin child.enumCard
  let pair (p : Δ.ι) :=
    Prod.map (Enumeration.equiv (SST ((2*j p.1) • ω (δ p.1) (g p.1))))
      (Enumeration.equiv (SST ((2*j p.1) • ω (δ p.1) (g p.1))))
  let f (p : Δ.ι) := ⇑(Enumeration.equiv (SST p.2.1.1.nu))
  have pairAt : Poly (Δ.all fun p => Fin (Enumeration.card
      (SST ((2*j p.1) • ω (δ p.1) (g p.1)))) × Fin (Enumeration.card
      (SST ((2*j p.1) • ω (δ p.1) (g p.1))))) fun q => pair q.1 q.2.1 :=
    (polyEnumerationPair base).weaken.app Poly.var
  have fAt := periodEnumerationIndex_poly child
  have lift := fam.map.le mem
  have cut := (fam.map.mul (fam.varpiZAt.intCast (Poly.const (1 : ℚ)))).le mem
  have comp := (fam.compAt fun i => decompHyp (hg i) (2*j i)).le mem
  exact (Poly.submatrix (e := f) (e' := pair) fi (ei.prod ei) lift.poly fAt pairAt).mk
    ((Poly.submatrix (e := f) (e' := pair) fi (ei.prod ei) cut.poly fAt pairAt).mk
      (Poly.submatrix (e := pair) (e' := f) (ei.prod ei) fi comp.poly pairAt fAt))

private theorem numberedRoundingLift_poly {Γ : Ctx} {r u : Γ.ι → ℕ}
    {R : ∀ i, Matrix (Fin (u i)) (Fin (r i) × Fin (r i)) ℚ}
    (hr : PolyU Γ r) (hu : PolyU Γ u) (hR : Poly Γ R) :
    Poly Γ fun i (a b : Fin (r i + r i)) (k : Fin (u i)) =>
      (Matrix.ofPairs (R i k)).dilation (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) := by
  let er := PolyEnum.fin hr
  let eu := PolyEnum.fin hu
  let eb := PolyEnum.fin (hr.un_add hr)
  apply Poly.lam eb
  apply Poly.lam eb.weaken
  apply Poly.lam eu.weaken.weaken
  let Ω := ((Γ.all fun i => Fin (r i+r i)).all fun p => Fin (r p.1+r p.1)).all fun p => Fin (u p.1.1)
  have a : Poly Ω fun p => finSumFinEquiv.symm p.1.1.2.1 :=
    hr.toPoly.weaken.weaken.weaken.fin_sumEquiv_symm Poly.var.weaken.weaken
  have b : Poly Ω fun p => finSumFinEquiv.symm p.1.2.1 :=
    hr.toPoly.weaken.weaken.weaken.fin_sumEquiv_symm Poly.var.weaken
  have k : Poly Ω fun p => p.2.1 := Poly.var
  have cut := hR.weaken.weaken.weaken.app k
  have base : Poly Ω fun p => Matrix.ofPairs (R p.1.1.1 p.2.1) := by
    apply Poly.lam er.weaken.weaken.weaken
    apply Poly.lam er.weaken.weaken.weaken.weaken
    exact cut.weaken.weaken.app (Poly.var.weaken.mk Poly.var)
  have zero : Poly Ω fun p => (0 : Matrix (Fin (r p.1.1.1)) (Fin (r p.1.1.1)) ℚ) :=
    Poly.lam er.weaken.weaken.weaken (Poly.lam er.weaken.weaken.weaken.weaken (Poly.const 0))
  exact ((Poly.fromBlocks zero base (Poly.transpose er.weaken.weaken.weaken base) zero).app a).app b

private theorem numberedRoundingTheta_poly {Γ : Ctx} {r u : Γ.ι → ℕ}
    {M : ∀ i, Matrix (Fin (u i)) (Fin (r i) × Fin (r i)) ℚ}
    (hr : PolyU Γ r) (hu : PolyU Γ u) (hM : Poly Γ M) :
    Poly Γ fun i (a b : Fin (r i)) (k : Fin (u i)) => M i k (a,b) + M i k (b,a) := by
  let er := PolyEnum.fin hr
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam (PolyEnum.fin hu).weaken.weaken
  let Ω := ((Γ.all fun i => Fin (r i)).all fun p => Fin (r p.1)).all fun p => Fin (u p.1.1)
  have a : Poly Ω fun p => p.1.1.2.1 := Poly.var.weaken.weaken
  have b : Poly Ω fun p => p.1.2.1 := Poly.var.weaken
  have k : Poly Ω fun p => p.2.1 := Poly.var
  let cut := hM.weaken.weaken.weaken.app k
  exact (cut.app (a.mk b)).rat_add (cut.app (b.mk a))

private theorem numberedRoundingComp_poly {Γ : Ctx} {r u : Γ.ι → ℕ}
    {M : ∀ i, Matrix (Fin (r i) × Fin (r i)) (Fin (u i)) ℚ}
    (hr : PolyU Γ r) (hu : PolyU Γ u) (hM : Poly Γ M) :
    Poly Γ fun i (k : Fin (u i)) (a b : Fin (r i)) => M i (a,b) k := by
  let er := PolyEnum.fin hr
  apply Poly.lam (PolyEnum.fin hu)
  apply Poly.lam er.weaken
  apply Poly.lam er.weaken.weaken
  let Ω := ((Γ.all fun i => Fin (u i)).all fun p => Fin (r p.1)).all fun p => Fin (r p.1.1)
  have k : Poly Ω fun p => p.1.1.2.1 := Poly.var.weaken.weaken
  have a : Poly Ω fun p => p.1.2.1 := Poly.var.weaken
  have b : Poly Ω fun p => p.2.1 := Poly.var
  exact (hM.weaken.weaken.weaken.app (a.mk b)).app k

set_option maxHeartbeats 1500000 in
theorem rationalTableauRoundingMaps_poly {Γ : Ctx} {δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i))) :
    let Δ := Γ.all fun i => AlphaEven (hg i) (2*j i)
    Poly Δ fun p =>
      let e := Enumeration.equiv (SST ((2*j p.1) • ω (δ p.1) (g p.1)))
      let f := Enumeration.equiv (SST p.2.1.1.nu)
      (rationalTableauRoundingLift p.2.1 e f, rationalTableauRoundingTheta p.2.1 e f,
        rationalTableauRoundingComp p.2.1 e f) := by
  let Δ := Γ.all fun i => AlphaEven (hg i) (2*j i)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let fam := Maps.Family.alpha (hg := hg) hδ hg' hm roomBound
  let mem : Δ.Le (Γ.all fun i => Alpha (hg i) (2*j i)) (fun p => ⟨p.1,p.2.1.1,trivial⟩) :=
    Ctx.Le.even
  have base : PolyEnum Δ fun p => SST ((2*j p.1) • ω (δ p.1) (g p.1)) := fam.base.enum.weaken
  let child := (fam.shape.le mem).enum
  let r := base.enumCard
  let u := child.enumCard
  have data := numberedTableauRoundingMatrices_poly hg hδ hg' hj roomBound
  have lift := numberedRoundingLift_poly r u data.fst
  have theta := numberedRoundingTheta_poly r u data.snd.fst
  have comp := numberedRoundingComp_poly r u data.snd.snd
  refine (lift.congr (fun p => ?_)).mk (theta.mk comp)
  funext a b k
  unfold rationalTableauRoundingLift roundingBlockCoordinates
  cases ha : finSumFinEquiv.symm a <;> cases hb : finSumFinEquiv.symm b <;>
    simp only [Equiv.trans_apply, ha, hb, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
    <;> rfl

end PrimeFiltration.OneField
