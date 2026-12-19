import PrimeFiltration.TableCalculus
import PrimeFiltration.PeriodTableauCovariance
import PrimeFiltration.SmoothTotientSketchCoins

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField ProbabilityTheory OneField
open scoped MatrixOrder ENNReal

variable {n r δ g j u : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} [Part3.Apps] [Pow2Rule]

/-- Compute both comparison metrics and both rational maps for a
rectangular tableau sketch, then make the fair-coin query. -/
noncomputable def smoothTableauCoinTrial {m N : ℕ} [NeZero m] (b : ℚ)
    (D : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :=
  smoothSketchCoinTrial m (nZ δ (2*j)) (tg δ g) (cLow δ) b D T
    (tableCalculusProject one hg e) (tableCalculusLift one e f) B
    (tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e)
    (tableWrittenWeylMetric T one x.2 (j • ω δ g) f)

noncomputable def tableTableauAccept {n δ g j r u : ℕ} (b : ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n δ) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (rows : Fin (sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)) → Fin r → Fin n → ℚ) : Prop :=
  primePowerComputedSketchAccept (nZ δ (2*j)) (tg δ g) (cLow δ) b T
    (tableCalculusProject one hg e) (tableCalculusLift one e f)
    B (tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e) (tableWrittenWeylMetric T one x.2 (j • ω δ g) f) rows

set_option maxHeartbeats 1200000 in
/-- The written exact test characterizes the intrinsic projection and lift
bounds for the original rectangular calculus, on every row batch. -/
theorem tableTableauAccept_iff (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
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
    tableTableauAccept b T one x hg e f B rows ↔
      AbsLe (C.proj (X - empirical)) (((b / 2^5 : ℚ) : F) • C.L.T) ∧
      ∀ l, AbsLe (C.lift₀ (z l)) (((sketchBound s b : ℚ) : F) • C.L'.T) := by
  let C := Square.calculus U hg j
  let s := sketchBatchSize n (3*C.nZ) C.t C.cStar
  let G := tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e
  let H := tableWrittenWeylMetric T one x.2 (j • ω δ g) f
  have metrics := tableCalculusMetrics_eq hT hOne x U hx v₀ hg e f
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
  unfold tableTableauAccept primePowerComputedSketchAccept
  exact primePowerSketchAccept_transported hT C e f
    (tableCalculusProject one hg e) (tableCalculusLift one e f) B
    ((b/2^5 : ℚ) • G) (sketchBound s b • H) rows (tableCalculusProject_eq hOne U hg e)
    (tableCalculusLift_eq hOne U hg e f) X _ _ matrix
    (scale e G C.L.T metrics.1 _) (scale f H C.L'.T metrics.2 _)

set_option maxHeartbeats 1200000 in
/-- Starting with a written covariance for a rectangular descent state,
a batch passes the actual written test with probability at least one half. -/
theorem smoothTableauCoinTrial_reject_half [Pow2Rule.Sound]
    {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {E : IntermediateField ℚ K} [IsTotallyReal E]
    (root : IsPrimitiveRoot ζ m) (basis : Basis (Fin n) ℤ (𝓞 E))
    (D : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ i, D.col i = (root.powerBasis ℚ).basis.equivFun ((basis i : E) : K))
    (short : ∀ (w : Place E) i, |w (basis i : E)| ≤ m)
    (hT : IsMultiplicationTable (basis.localizationLocalization ℚ (nonZeroDivisors ℤ) E) T)
    (one : Fin n → ℚ) (hOne : (basis.localizationLocalization ℚ (nonZeroDivisors ℤ) E).equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf (basis.localizationLocalization ℚ (nonZeroDivisors ℤ) E) x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g)) (b : ℚ) (hb : 0 < b)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (X : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) E)
    (matrix : B.map (basis.localizationLocalization ℚ (nonZeroDivisors ℤ) E).equivFun.symm = X.submatrix e e)
    (symmetric : X.IsSymm) (psd : ∀ v : Place E, (X.map v).PosSemidef)
    (upper : ∀ v : Place E, X.map v ≤ (b : ℝ) • (Square.calculus U hg j).L.T.map v) :
    (smoothTableauCoinTrial (m := m) b D T one x hg e f B).prob gauss (· = none) ≤ 1/2 := by
  classical
  let C := Square.calculus U hg j
  have metrics := tableCalculusMetrics_eq hT hOne x U hx v₀ hg e f
  dsimp only at metrics
  have bound := smoothComputedTableauSketch_reject_half root D cols short hT v₀ C (Square.valid_calculus U hg j hj)
    e f (tableCalculusProject one hg e) (tableCalculusLift one e f) B
    (tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e) (tableWrittenWeylMetric T one x.2 (j • ω δ g) f)
    b hb X symmetric (tableCalculusProject_eq hOne U hg e) (tableCalculusLift_eq hOne U hg e f)
    matrix metrics.1 metrics.2 psd upper
  dsimp only at bound ⊢
  unfold smoothTableauCoinTrial
  exact smoothSketchCoinTrial_reject_half m _ _ _ b D T _ _ B _ _ bound

set_option maxHeartbeats 1300000 in
/-- Every successful program answer is the actual empirical covariance of
a batch satisfying the two intrinsic sketch bounds. This is independent
of the law of the supplied bits. -/
theorem smoothTableauCoinTrial_sure [Pow2Rule.Sound] {m N : ℕ} [NeZero m]
    (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (D₀ : Matrix (Fin N) (Fin n) ℚ)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g)) (b : ℚ) (hb : 0 < b)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (X : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) F)
    (matrix : B.map θ.equivFun.symm = X.submatrix e e)
    (answers : AllowedAnswers SamplingAndCoins) :
    let s := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
    (smoothTableauCoinTrial (m := m) b D₀ T one x hg e f B).Sure answers fun opt =>
      ∀ D, opt = some D → ∃ z : Fin s → SST ((2*j) • ω δ g) → F,
        D.map θ.equivFun.symm = (tableauCovariance z).submatrix e e ∧
          IsTableauSketch (calculus U hg j) b X z := by
  classical
  let s := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
  let C := calculus U hg j
  dsimp only
  intro opt out D ok
  have witness := smoothSketchCoinTrial_out m (nZ δ (2*j)) (tg δ g) (cLow δ) b D₀ T
    (tableCalculusProject one hg e) (tableCalculusLift one e f) B
    (tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e)
    (tableWrittenWeylMetric T one x.2 (j • ω δ g) f) answers opt out D ok
  obtain ⟨rows, D_eq, accepted⟩ := witness
  let z (l : Fin s) (q : SST ((2*j) • ω δ g)) := θ.equivFun.symm (rows l (e.symm q))
  have test := (tableTableauAccept_iff hT one hOne x U hx v₀ hg e f b B X matrix rows).1 accepted
  have hs := (sketchBatchSize_spec n (3*C.nZ) C.t C.cStar (Rat.cast_pos.2 hb)).1
  have hρsq := (sketchRoundLoss_spec C.t C.cStar hs hb).2.1
  refine ⟨z, ?_, isTableauSketch_of_accept C (valid_calculus U hg j hj) hb hρsq X z test.1 test.2⟩
  rw [D_eq, periodMeanSq_eq_of_table hT rows]
  apply Matrix.ext
  intro i l
  simp only [tableauCovariance, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply,
    sqf, Matrix.vecMulVec_apply, z, Equiv.symm_apply_apply]

end PrimeFiltration
