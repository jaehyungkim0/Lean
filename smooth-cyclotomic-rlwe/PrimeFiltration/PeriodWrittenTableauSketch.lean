import PrimeFiltration.PeriodCalculusMetric
import PrimeFiltration.PeriodTableauSketchTrial

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField ProbabilityTheory
open scoped MatrixOrder

/-- One batch of the rectangular descent sketch from the written Gram
matrix and the current covariance. -/
noncomputable def writtenTableauSketch {n δ g j r : ℕ} (p : ℕ) (b : ℚ)
    (cells : List (List ℕ)) (x : WrittenLattice n δ) (hg : g ≤ δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Σ L : ℕ, (Fin (sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)) → Fin L → Bool) →
      Fin (sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)) → Fin r → Fin n → ℚ :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let G := writtenRectangularMetric T x.2 hg e
  computedSketchTrial p (nZ δ (2*j)) (tg δ g) (cLow δ) b cells B G

/-- The exact acceptance test with both comparison metrics and both maps
constructed from the written input and the two tableau enumerations. -/
noncomputable def writtenTableauAccept {n δ g j r u : ℕ} (p : ℕ) (b : ℚ)
    (cells : List (List ℕ)) (x : WrittenLattice n δ) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (rows : Fin (sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)) → Fin r → Fin n → ℚ) : Prop :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  computedSketchAccept p (nZ δ (2*j)) (tg δ g) (cLow δ) b cells
    (periodCalculusProject n hg e) (periodCalculusLift n e f)
    B (writtenRectangularMetric T x.2 hg.2.le e) (writtenRectangularMetric T x.2 hg.2.le f) rows

variable {p n δ g j r u : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1200000 in
/-- The written exact test characterizes the intrinsic projection and lift
bounds for the original rectangular calculus, on every row batch. -/
theorem writtenTableauAccept_iff (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g)) (b : ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (X : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) F)
    (matrix : B.map θ.equivFun.symm = X.submatrix e e)
    (rows : Fin (sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)) → Fin r → Fin n → ℚ) :
    let C := Square.calculus U hg j
    let s := sketchBatchSize n (3*C.nZ) C.t C.cStar
    let z (l : Fin s) := fun q => θ.equivFun.symm (rows l (e.symm q))
    let empirical := (s : F)⁻¹ • ∑ l, sqf (z l)
    writtenTableauAccept p b (writeCells A) x hg e f B rows ↔
      AbsLe (C.proj (X - empirical)) (((b / 2^5 : ℚ) : F) • C.L.T) ∧
      ∀ l, AbsLe (C.lift₀ (z l)) (((sketchBound s b : ℚ) : F) • C.L'.T) := by
  let C := Square.calculus U hg j
  let s := sketchBatchSize n (3*C.nZ) C.t C.cStar
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let G := writtenRectangularMetric T x.2 hg.2.le e
  let H := writtenRectangularMetric T x.2 hg.2.le f
  have metrics := writtenCalculusMetrics_eq hz pres size x U hx v₀ hg e f
  dsimp only at metrics
  have scale {a : ℕ} {I : Type} (v : Fin a ≃ I)
      (G' : Matrix (Fin a) (Fin a) (Fin n → ℚ)) (H' : Matrix I I F)
      (rel : G'.map θ.equivFun.symm = H'.submatrix v v) (c : ℚ) :
      (c • G').map θ.equivFun.symm = ((c : F) • H').submatrix v v := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.submatrix_apply, map_smul]
    rw [Rat.cast_smul_eq_qsmul F]
    exact congrArg (c • ·) (congrFun₂ rel i j)
  dsimp only
  unfold writtenTableauAccept computedSketchAccept
  rw [readPeriodCells_write]
  exact periodSketchAccept_transported hz pres size realField C e f
    (periodCalculusProject n hg e) (periodCalculusLift n e f) B
    ((b/2^5 : ℚ) • G) (sketchBound s b • H) rows (periodCalculusProject_eq hz pres U hg e)
    (periodCalculusLift_eq hz pres U hg e f) X _ _ matrix
    (scale e G C.L.T metrics.1 _) (scale f H C.L'.T metrics.2 _)

set_option maxHeartbeats 1200000 in
/-- Starting with a written covariance for a rectangular descent state,
a batch passes the actual written test with probability at least one half. -/
theorem writtenTableauSketch_reject_half [Pow2Rule.Sound] [IsTotallyReal F]
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g)) (b : ℚ) (hb : 0 < b)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (X : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) F)
    (matrix : B.map θ.equivFun.symm = X.submatrix e e)
    (symmetric : X.IsSymm) (psd : ∀ v : Place F, (X.map v).PosSemidef)
    (upper : ∀ v : Place F, X.map v ≤ (b : ℝ) • (Square.calculus U hg j).L.T.map v) :
    let s := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
    let trial := writtenTableauSketch p b (writeCells A) x hg.2.le e B
    (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob {bits |
      ¬ writtenTableauAccept p b (writeCells A) x hg e f B (trial.2 bits)} ≤ 1/2 := by
  classical
  let C := Square.calculus U hg j
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  have metrics := writtenCalculusMetrics_eq hz pres size x U hx v₀ hg e f
  dsimp only at metrics
  have bound := computedTableauSketch_reject_half hz pres size realField v₀ C (Square.valid_calculus U hg j hj)
    e f (periodCalculusProject n hg e) (periodCalculusLift n e f) B
    (writtenRectangularMetric T x.2 hg.2.le e) (writtenRectangularMetric T x.2 hg.2.le f)
    b hb X symmetric (periodCalculusProject_eq hz pres U hg e) (periodCalculusLift_eq hz pres U hg e f)
    matrix metrics.1 metrics.2 psd upper
  dsimp only at bound ⊢
  unfold writtenTableauSketch writtenTableauAccept
  rw [readPeriodCells_write]
  exact bound

end PrimeFiltration.OneField
