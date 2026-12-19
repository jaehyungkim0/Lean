import PrimeFiltration.SmoothTotientSketchGrid
import PrimeFiltration.SmoothTotientTableauCoins
import PrimeFiltration.PeriodTableauGrid

namespace PrimeFiltration
open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField OneField
open scoped MatrixOrder

/-- Fixed grid for every covariance trial at a chosen rectangular shape. -/
noncomputable def smoothTableauGrid {n δ g j r : ℕ} (m : ℕ) (b : ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) : ℕ × ℚ :=
  smoothSketchGrid m (nZ δ (2*j)) (tg δ g) (cLow δ) b T (tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e)

variable {m n δ g j r u : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ}
    [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 2600000 in
/-- On any eligible covariance, every successful coin-trial answer has a
certificate in the fixed grid, regardless of the supplied coin answers. -/
theorem smoothTableauCoinTrial_grid
    (hz : IsPrimitiveRoot ζ m) (basis : Basis (Fin n) ℤ (𝓞 F)) (hBasis : ∀ i, (basis i : F) = θ i)
    (D : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ i, D.col i = (hz.powerBasis ℚ).basis.equivFun ((basis i : F) : K))
    (short : ∀ (v : Place F) i, |v (basis i : F)| ≤ m)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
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
    let grid := smoothTableauGrid m b T one x e
    (smoothTableauCoinTrial (m := m) b D T one x hg e f B).Sure answers
      fun opt => ∀ cov ∈ opt, TableauGridCovariance T grid s cov := by
  classical
  let C := calculus U hg j
  let G := tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e
  have metric : G.map θ.equivFun.symm = C.L.T.submatrix e e := by
    exact (tableCalculusMetrics_eq hT hOne x U hx v₀ hg e f).1
  have pos (v : Place F) : ((G.map θ.equivFun.symm).map v).PosDef := by
    rw [metric]
    exact (C.L.totPos v).submatrix e.injective
  have psd' (v : Place F) : ((B.map θ.equivFun.symm).map v).PosSemidef := by
    rw [matrix]
    exact (psd v).submatrix e
  have upper' (v : Place F) : (B.map θ.equivFun.symm).map v ≤ (b : ℝ) • (G.map θ.equivFun.symm).map v := by
    rw [matrix, metric]
    exact Matrix.submatrix_mono (upper v) e
  have basisEq : basis.localizationLocalization ℚ (nonZeroDivisors ℤ) F = θ := by
    apply DFunLike.ext
    intro i
    exact (Basis.localizationLocalization_apply ..).trans (hBasis i)
  subst θ
  have grid := smoothComputedSketchTrial_onGrid hz D cols short hT v₀
    (nZ δ (2*j)) (tg δ g) (cLow δ) B G b hb pos psd' upper'
  dsimp only at grid
  let Z := nZ δ (2*j)
  let t := tg δ g
  let c := cLow δ
  let s := sketchBatchSize n (3*Z) t c
  let trial := smoothComputedSketchTrial m Z t c b D T B G
  let accept := tableTableauAccept b T one x hg e f B
  change ((coins (s*trial.1)).bind (fun bits =>
    let rows := trial.2 (fun i j => bits (finProdFinEquiv (i,j)))
    Alg.step [] (if accept rows then some (periodMeanSq T rows) else none))).Sure answers
      (fun opt => ∀ cov ∈ opt, TableauGridCovariance T (smoothTableauGrid m b T one x e) s cov)
  intro opt out cov ok
  obtain ⟨bits, _, result⟩ := Alg.out_bind.mp out
  let rows := trial.2 (fun i j => bits (finProdFinEquiv (i,j)))
  have accepted : (if accept rows then some (periodMeanSq T rows) else none) = some cov :=
    (Alg.out_step.mp result).symm.trans ok
  split at accepted
  · refine ⟨rows, ?_, (Option.some.inj accepted).symm⟩
    exact grid (fun i j => bits (finProdFinEquiv (i,j)))
  · contradiction

end PrimeFiltration
