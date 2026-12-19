import PrimeFiltration.PeriodCalculusMaps
import QL.P01.Counts.Elementary.Pieces

namespace PrimeFiltration.OneField
open QL QL.Shape QL.Square QL.Maps Matrix

theorem periodEnumerationEquiv_poly {Γ : Ctx} {J : Γ.ι → Type}
    [∀ i, Enc (J i)] [∀ i, Enumeration (J i)] (hJ : PolyEnum Γ J) :
    Poly Γ fun i => ⇑(Enumeration.equiv (J i)) :=
  (Poly.lam (f := fun i (j : J i) => j) hJ Poly.var).fun_equiv

theorem polyEnumerationPair {Γ : Ctx} {J : Γ.ι → Type}
    [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)] [∀ i, Enumeration (J i)]
    (hJ : PolyEnum Γ J) :
    Poly Γ fun i => Prod.map (Enumeration.equiv (J i)) (Enumeration.equiv (J i)) := by
  have e := periodEnumerationEquiv_poly hJ
  let hFin := PolyEnum.fin hJ.enumCard
  apply Poly.lam (hFin.prod hFin)
  exact (e.weaken.app Poly.var.fst).mk (e.weaken.app Poly.var.snd)

theorem periodEnumerationIndex_poly {Γ : Ctx} {J : Γ.ι → Type}
    [∀ i, Enc (J i)] [∀ i, Enumeration (J i)] (hJ : PolyEnum Γ J) :
    Poly (Γ.all fun i => Fin (Enumeration.card (J i))) fun p =>
      Enumeration.equiv (J p.1) p.2.1 :=
  (periodEnumerationEquiv_poly hJ).weaken.app Poly.var

private theorem polyEnumerationPairIndex {Γ : Ctx} {J : Γ.ι → Type}
    [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)] [∀ i, Enumeration (J i)]
    (hJ : PolyEnum Γ J) :
    Poly (Γ.all fun i => Fin (Enumeration.card (J i)) × Fin (Enumeration.card (J i))) fun p =>
      Prod.map (Enumeration.equiv (J p.1)) (Enumeration.equiv (J p.1)) p.2.1 :=
  (polyEnumerationPair hJ).weaken.app Poly.var

set_option maxHeartbeats 1000000 in
/-- Compute the actual rational projection in the enumerated semistandard
coordinates, and write its coefficients in the period basis. -/
theorem periodCalculusProject_poly {Γ : Ctx} {n δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (hn : PolyEnum Γ fun i => Fin (n i))
    (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2 * (2 * j i))) :
    Poly Γ fun i => periodCalculusProject (n i) (hg i)
      (Enumeration.equiv (SST ((2 * j i) • ω (δ i) (g i)))) := by
  let m i := 2 * j i
  have hm : PolyU Γ m := (Poly.un_const 2).un_mul hj
  let fam := Maps.Family.alpha (hg := hg) hδ hg' hm roomBound
  have frame := fam.base.enum
  have even := Idx.alphaEven (hg := hg) hδ hg' hm roomBound
  have low := (fam.projLowMat hδ hg' even (fam.compAt fun i => decompHyp (hg i) (m i))).poly
  have e := polyEnumerationPairIndex frame
  let fins := PolyEnum.fin frame.enumCard
  let label (i : Γ.ι) :=
    Prod.map (Enumeration.equiv (SST (m i • ω (δ i) (g i))))
      (Enumeration.equiv (SST (m i • ω (δ i) (g i))))
  have sub := Poly.submatrix (e := label) (e' := label) (fins.prod fins) (fins.prod fins) low e e
  exact writeRationalPeriodMatrix_poly hn (fins.prod fins) (fins.prod fins)
    (Poly.transpose (fins.prod fins) sub)

set_option maxHeartbeats 1200000 in
/-- Compute the actual rational lift in the two enumerated semistandard
coordinate sets and write it over the period basis. -/
theorem periodCalculusLift_poly {Γ : Ctx} {n δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (hn : PolyEnum Γ fun i => Fin (n i))
    (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2 * j i)) :
    Poly Γ fun i => periodCalculusLift (n i)
      (Enumeration.equiv (SST ((2 * j i) • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i)))) := by
  let m i := 2 * j i
  have hm : PolyU Γ m := (Poly.un_const 2).un_mul hj
  have full := (Flags.power hδ hg' hm.toPoly roomBound fun _ => le_rfl).enum
  have half := (Flags.power hδ hg' hj.toPoly roomBound fun _ => by omega).enum
  have lift := Poly.ssMap_projSq hδ hg' hj roomBound hg
  have e := periodEnumerationIndex_poly full
  have f := polyEnumerationPairIndex half
  let upper := PolyEnum.fin full.enumCard
  let lower := PolyEnum.fin half.enumCard
  let label (i : Γ.ι) :=
    Prod.map (Enumeration.equiv (SST (j i • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i))))
  have sub := Poly.submatrix (e := fun i => ⇑(Enumeration.equiv (SST (m i • ω (δ i) (g i)))))
    (e' := label) upper (lower.prod lower) lift e f
  exact writeRationalPeriodMatrix_poly hn (lower.prod lower) upper (Poly.transpose (lower.prod lower) sub)

end PrimeFiltration.OneField
