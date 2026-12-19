import PrimeFiltration.PeriodSketchGrid
import PrimeFiltration.PeriodTableauCoinTrial

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField
open scoped MatrixOrder

/-- A written covariance generated from rows on the fixed grid. -/
def TableauGridCovariance {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (grid : ℕ × ℚ) (s : ℕ)
    (D : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Prop :=
  ∃ rows : Fin s → Fin r → Fin n → ℚ, (∀ l j a, OnSketchGrid grid (rows l j a)) ∧ D = periodMeanSq T rows

theorem tableauGridCovariance_small {Γ : Ctx} {n r s : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {grid : Γ.ι → ℕ × ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hs : PolyU Γ s) (hT : Poly Γ T) (hGrid : Poly Γ grid) :
    Small Γ (fun i => Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ))
      fun i D => TableauGridCovariance (T i) (grid i) (s i) D := by
  have smallRows := (((onSketchGrid_small hGrid).finPi hn.bd).finPi hr.bd).finPi hs.bd
  exact smallRows.image (periodMeanSq_poly (PolyEnum.fin hn.weaken) (PolyEnum.fin hr.weaken)
    hs.weaken hT.weaken Poly.var)

/-- Fixed grid for every covariance trial at a chosen rectangular shape. -/
noncomputable def writtenTableauGrid {n δ g j r : ℕ} (p : ℕ) (b : ℚ)
    (cells : List (List ℕ)) (x : WrittenLattice n δ) (hg : g ≤ δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) : ℕ × ℚ :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  sketchGrid p (nZ δ (2*j)) (tg δ g) (cLow δ) b cells (writtenRectangularMetric T x.2 hg e)

variable {p n δ g j r u : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1400000 in
/-- On any eligible covariance, every successful coin-trial answer has a
certificate in the fixed grid, regardless of the supplied coin answers. -/
theorem tableauCoinTrial_grid
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g)) (b : ℚ) (hb : 0 < b)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (X : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) F)
    (matrix : B.map θ.equivFun.symm = X.submatrix e e)
    (psd : ∀ v : Place F, (X.map v).PosSemidef)
    (upper : ∀ v : Place F, X.map v ≤ (b : ℝ) • (calculus U hg j).L.T.map v)
    (answers : AllowedAnswers SamplingAndCoins) :
    let s := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
    let T := periodMultiplicationTable p (readPeriodCells n (writeCells A))
    let grid := writtenTableauGrid p b (writeCells A) x hg.2.le e
    (tableauCoinTrial p b (writeCells A) x hg e f B).Sure answers
      fun opt => ∀ D ∈ opt, TableauGridCovariance T grid s D := by
  let C := calculus U hg j
  let T := periodMultiplicationTable p (readPeriodCells n (writeCells A))
  let G := writtenRectangularMetric T x.2 hg.2.le e
  have metric : G.map θ.equivFun.symm = C.L.T.submatrix e e := by
    unfold G T
    rw [readPeriodCells_write]
    exact (writtenCalculusMetrics_eq hz pres size x U hx v₀ hg e f).1
  have pos (v : Place F) : ((G.map θ.equivFun.symm).map v).PosDef := by
    rw [metric]
    exact (C.L.totPos v).submatrix e.injective
  have psd' (v : Place F) : ((B.map θ.equivFun.symm).map v).PosSemidef := by
    rw [matrix]
    exact (psd v).submatrix e
  have upper' (v : Place F) : (B.map θ.equivFun.symm).map v ≤ (b : ℝ) • (G.map θ.equivFun.symm).map v := by
    rw [matrix, metric]
    exact Matrix.submatrix_mono (upper v) e
  have grid := computedSketchTrial_onGrid hz pres size realField v₀
    (nZ δ (2*j)) (tg δ g) (cLow δ) B G b hb pos psd' upper'
  dsimp only at grid ⊢
  intro opt out D ok
  obtain ⟨bits, _, hout⟩ := Alg.out_bind.mp out
  have proved := (Alg.out_step.mp hout).symm.trans ok
  unfold tableauCoinOutput at proved
  dsimp only at proved
  split_ifs at proved
  exact ⟨_, grid (fun i l => bits (finProdFinEquiv (i,l))), (Option.some.inj proved).symm⟩

end PrimeFiltration.OneField
