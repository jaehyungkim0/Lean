import PrimeFiltration.PeriodSquareMaps
import PrimeFiltration.PeriodCalculusMapsCost
import QL.P01.Counts.Elementary.Maps

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Square QL.Maps Matrix

set_option maxHeartbeats 1500000 in
theorem numberedSquareRoundingMatrices_poly {Γ : Ctx} {δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    (hν : Poly Γ ν) (roomBound : PBd Γ fun i => room (δ i) (2*(ν i).cols)) :
    let Δ := Γ.all fun i => Path (ν i) (ν i)
    Poly Δ fun p =>
      let e := Enumeration.equiv (SST (ν p.1))
      let f := Enumeration.equiv (SST p.2.1.shape)
      let R := ssMap p.2.1.R
      let V := (varpiZ Path.R p.2.1).map (Int.cast : ℤ → ℚ)
      let pair := Prod.map e e
      (R.submatrix f pair, (R * V).submatrix f pair, (compMat p.2.1.R).submatrix pair f) := by
  let Δ := Γ.all fun i => Path (ν i) (ν i)
  let fam := Maps.Family.path hν roomBound
  have base : PolyEnum Δ fun p => SST (ν p.1) := fam.base.enum.weaken
  let child := fam.shape.enum
  let ei := PolyEnum.fin base.enumCard
  let fi := PolyEnum.fin child.enumCard
  let pair (p : Δ.ι) := Prod.map (Enumeration.equiv (SST (ν p.1))) (Enumeration.equiv (SST (ν p.1)))
  let f (p : Δ.ι) := ⇑(Enumeration.equiv (SST p.2.1.shape))
  have pairAt : Poly (Δ.all fun p => Fin (Enumeration.card (SST (ν p.1))) ×
      Fin (Enumeration.card (SST (ν p.1)))) fun q => pair q.1 q.2.1 :=
    (polyEnumerationPair base).weaken.app Poly.var
  have fAt := periodEnumerationIndex_poly child
  have lift := fam.map
  have cut := fam.map.mul (fam.varpiZAt.intCast (Poly.const (1 : ℚ)))
  have comp := fam.compAt fun i => decompHyp_path (ν i) (ν i)
  exact (Poly.submatrix (e := f) (e' := pair) fi (ei.prod ei) lift.poly fAt pairAt).mk
    ((Poly.submatrix (e := f) (e' := pair) fi (ei.prod ei) cut.poly fAt pairAt).mk
      (Poly.submatrix (e := pair) (e' := f) (ei.prod ei) fi comp.poly pairAt fAt))

private theorem poly_dilatedRows {Γ : Ctx} {r u : Γ.ι → ℕ}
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
  let Δ := ((Γ.all fun i => Fin (r i+r i)).all fun p => Fin (r p.1+r p.1)).all fun p => Fin (u p.1.1)
  have a : Poly Δ fun p => finSumFinEquiv.symm p.1.1.2.1 :=
    hr.toPoly.weaken.weaken.weaken.fin_sumEquiv_symm Poly.var.weaken.weaken
  have b : Poly Δ fun p => finSumFinEquiv.symm p.1.2.1 :=
    hr.toPoly.weaken.weaken.weaken.fin_sumEquiv_symm Poly.var.weaken
  have k : Poly Δ fun p => p.2.1 := Poly.var
  have row := hR.weaken.weaken.weaken.app k
  have base := Poly.ofPairs er.weaken.weaken.weaken er.weaken.weaken.weaken row
  have zero : Poly Δ fun p => (0 : Matrix (Fin (r p.1.1.1)) (Fin (r p.1.1.1)) ℚ) :=
    Poly.lam er.weaken.weaken.weaken (Poly.lam er.weaken.weaken.weaken.weaken (Poly.const 0))
  exact ((Poly.fromBlocks zero base (Poly.transpose er.weaken.weaken.weaken base) zero).app a).app b

private theorem poly_doubledRows {Γ : Ctx} {r u : Γ.ι → ℕ}
    {M : ∀ i, Matrix (Fin (u i)) (Fin (r i) × Fin (r i)) ℚ}
    (hr : PolyU Γ r) (hu : PolyU Γ u) (hM : Poly Γ M) :
    Poly Γ fun i (a b : Fin (r i)) (k : Fin (u i)) => 2 * M i k (a,b) := by
  let er := PolyEnum.fin hr
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam (PolyEnum.fin hu).weaken.weaken
  let Ω := ((Γ.all fun i => Fin (r i)).all fun p => Fin (r p.1)).all fun p => Fin (u p.1.1)
  have a : Poly Ω fun p => p.1.1.2.1 := Poly.var.weaken.weaken
  have b : Poly Ω fun p => p.1.2.1 := Poly.var.weaken
  have k : Poly Ω fun p => p.2.1 := Poly.var
  exact (Poly.const 2).rat_mul ((hM.weaken.weaken.weaken.app k).app (a.mk b))

private theorem poly_compositionRows {Γ : Ctx} {r u : Γ.ι → ℕ}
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

set_option maxHeartbeats 1600000 in
theorem rationalSquareRoundingMaps_poly {Γ : Ctx} {δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    (hν : Poly Γ ν) (roomBound : PBd Γ fun i => room (δ i) (2*(ν i).cols)) :
    let Δ := Γ.all fun i => Path (ν i) (ν i)
    Poly Δ fun p =>
      let e := Enumeration.equiv (SST (ν p.1))
      let f := Enumeration.equiv (SST p.2.1.shape)
      (rationalSquareRoundingLift p.2.1 e f, rationalSquareRoundingTheta p.2.1 e f,
        rationalSquareRoundingComp p.2.1 e f) := by
  let Δ := Γ.all fun i => Path (ν i) (ν i)
  let fam := Maps.Family.path hν roomBound
  let er : PolyEnum Δ (fun p => SST (ν p.1)) := fam.base.enum.weaken
  let eu := fam.shape.enum
  let e := fun (p : Δ.ι) => Enumeration.equiv (SST (ν p.1))
  let f := fun (p : Δ.ι) => Enumeration.equiv (SST p.2.1.shape)
  have nums := numberedSquareRoundingMatrices_poly hν roomBound
  have lift : Poly Δ fun p => rationalSquareRoundingLift p.2.1 (e p) (f p) := by
    refine (poly_dilatedRows er.enumCard eu.enumCard nums.fst).congr ?_
    intro p
    funext i j k
    unfold rationalSquareRoundingLift roundingBlockCoordinates
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
      simp [dilation, hi, hj, Matrix.submatrix_apply, e, f]
  exact lift.mk ((poly_doubledRows er.enumCard eu.enumCard nums.snd.fst).mk
    (poly_compositionRows er.enumCard eu.enumCard nums.snd.snd))

end PrimeFiltration.OneField
