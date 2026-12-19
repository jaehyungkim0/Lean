import SubexponentialFiltration.AscendingCalibration
import PrimeFiltration.PeriodTableauLowRankCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Boot QL.Descent PrimeFiltration OneField

theorem stageQuadricCalibration_poly {Γ : Ctx} {m n j : Γ.ι → ℕ}
    (hm : Poly Γ m) (hn : Poly Γ n) (hj : Poly Γ j) :
    Poly Γ fun i => stageQuadricCalibration (m i) (n i) (j i) :=
  binaryCalibration_poly (hn.nat_mul hm) hn hj
    (((QL.Poly.const 2).nat_mul hj).nat_add (QL.Poly.const 1))

theorem stageCalibration_polyU {Γ : Ctx} {m n J b : Γ.ι → ℕ}
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hJ : Poly Γ J) (hb : PolyU Γ b) :
    PolyU Γ fun i => stageCalibration (m i) (n i) (J i) (b i) := by
  let nm := hn.un_mul hm
  let log := ((QL.Poly.const 2).nat_mul hJ).un_log2.un_succ
  let Δ := (((Poly.un_const (200+cLow 2)).un_add nm).un_add
    ((Poly.un_const 3).un_mul hn)).un_add ((Poly.un_const 66).un_mul log)
  exact (((Poly.un_const (2^90)).un_mul (nm.un_succ.un_pow 6)).un_mul
    ((Δ.un_pow 182).un_succ.un_pow 2)).un_mul hb.un_succ

theorem stageChildCutoff_poly {Γ : Ctx} {m n : Γ.ι → ℕ}
    (hm : Poly Γ m) (hn : Poly Γ n) :
    Poly Γ fun i => stageChildCutoff (m i) (n i) :=
  (QL.Poly.const 2).nat_pow ((QL.Poly.const 2).un_clog
    (((QL.Poly.const 4096).nat_mul hn).nat_mul hm))

theorem binarySketchBatch_polyU {Γ : Ctx} {m n j J b : Γ.ι → ℕ}
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hj : Poly Γ j) (hJ : Poly Γ J) (hb : PolyU Γ b)
    (mp : ∀ i, 0 < m i) (np : ∀ i, 0 < n i) (jmin : ∀ i, 2 ≤ j i) (jmax : ∀ i, j i ≤ J i) :
    PolyU Γ fun i => sketchBatchSize (n i) (3*nZ 2 (2*j i)) (tg 2 1) (cLow 2) := by
  have p := tableauBatch_poly hn.toPoly (Poly.un_const 2) (QL.Poly.const 1) hj (fun _ => by decide)
  refine PolyU.of_le p (stageCalibration_polyU hm hn hJ hb) ?_
  intro i
  obtain ⟨_,_,_,cal⟩ := ascendingCalibration_bounds (b := b i) (mp i) (np i) (jmin i) (jmax i)
  obtain ⟨_,hc,_,_,_⟩ := stageCalibration_bounds (b := b i) (mp i) (np i)
    (show 1 ≤ j i by have := jmin i; omega) (jmax i)
  have one : 1 ≤ tableauRoundCount (writtenShapeRank ((2*j i) • ω 2 1)) (cLow 2) := by
    unfold tableauRoundCount
    omega
  let B := sketchBatchSize (n i) (3*nZ 2 (2*j i)) (tg 2 1) (cLow 2)
  have bound : B ≤ B^2 := Nat.le_self_pow (by decide : 2 ≠ 0) B
  exact bound.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < 6*tableauRoundCount
    (writtenShapeRank ((2*j i) • ω 2 1)) (cLow 2))).trans ((Nat.le_succ _).trans (cal.trans hc)))

end SubexponentialFiltration
