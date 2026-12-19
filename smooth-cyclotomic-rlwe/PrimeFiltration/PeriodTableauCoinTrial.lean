import PrimeFiltration.PeriodWrittenTableauSketchCost
import PrimeFiltration.PeriodTableauCovariance
import QL.Text.Alg.Ask.Sampling
import QL.Text.Alg.Loops.Attempts
import QL.Run.Texts.Sampling

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField ProbabilityTheory
open scoped MatrixOrder ENNReal

/-- One exact tableau trial returns the written empirical covariance on
acceptance and an explicit failure otherwise. -/
noncomputable def tableauCoinOutput {n δ g j r u : ℕ} (p : ℕ) (b : ℚ)
    (cells : List (List ℕ)) (x : WrittenLattice n δ) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (bits : Fin (sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)) →
      Fin (inputFactors p cells B).length → Bool) :
    Option (Matrix (Fin r) (Fin r) (Fin n → ℚ)) :=
  let trial := writtenTableauSketch p b cells x hg.2.le e B
  let rows := trial.2 bits
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  open Classical in if writtenTableauAccept p b cells x hg e f B rows then some (periodMeanSq T rows) else none

/-- The program asks only for fair bits and then runs the deterministic
written trial and exact acceptance computation. -/
noncomputable def tableauCoinTrial {n δ g j r u : ℕ} (p : ℕ) (b : ℚ)
    (cells : List (List ℕ)) (x : WrittenLattice n δ) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Alg SamplingAndCoins (Option (Matrix (Fin r) (Fin r) (Fin n → ℚ))) :=
  (coins (sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ) * (inputFactors p cells B).length)).bind
    fun bits => Alg.step [] (tableauCoinOutput p b cells x hg e f B
      fun i l => bits (finProdFinEquiv (i,l)))

private def coinMatrix (s L : ℕ) : (Fin (s*L) → Bool) ≃ (Fin s → Fin L → Bool) where
  toFun b i j := b (finProdFinEquiv (i,j))
  invFun f q := f (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2
  left_inv b := by
    funext q
    change b (finProdFinEquiv (finProdFinEquiv.symm q)) = b q
    rw [Equiv.apply_symm_apply]
  right_inv f := by
    funext i j
    change f (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = f i j
    rw [Equiv.symm_apply_apply]

variable {p n δ g j r u : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [IsTotallyReal F]

set_option maxHeartbeats 1100000 in
/-- The fair-coin program inherits the one-half rejection bound for the
actual written covariance and built rectangular comparison metrics. -/
theorem tableauCoinTrial_reject_half
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g)) (b : ℚ) (hb : 0 < b)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (X : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) F)
    (matrix : B.map θ.equivFun.symm = X.submatrix e e)
    (symmetric : X.IsSymm) (psd : ∀ v : Place F, (X.map v).PosSemidef)
    (upper : ∀ v : Place F, X.map v ≤ (b : ℝ) • (calculus U hg j).L.T.map v) :
    (tableauCoinTrial p b (writeCells A) x hg e f B).prob gauss (· = none) ≤ 1/2 := by
  let s := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
  let L := (inputFactors p (writeCells A) B).length
  let A₀ := tableauCoinOutput p b (writeCells A) x hg e f B
  let Result (bits : Fin (s*L) → Bool) := A₀ (coinMatrix s L bits) = none
  have half := writtenTableauSketch_reject_half hz pres size realField x U hx v₀ hg hj e f b hb
    B X matrix symmetric psd upper
  change (coins (s*L)).prob gauss Result ≤ 1/2
  refine (Alg.prob_ask_le (L := gauss) (q := Sum.inr (s*L)) (r := 1/2) (P := Result) ?_).trans_eq ?_
  · intro μ distribution
    change μ = PMF.uniformOfFintype (Fin (s*L) → Bool) at distribution
    rw [distribution]
    have equ := PMF.map_uniform_equiv (coinMatrix s L)
    have h : (PMF.uniformOfFintype (Fin s → Fin L → Bool)).prob {bits | A₀ bits = none} ≤ 1/2 := by
      have none (bits : Fin s → Fin L → Bool) : A₀ bits = none ↔
          ¬ writtenTableauAccept p b (writeCells A) x hg e f B
            ((writtenTableauSketch p b (writeCells A) x hg.2.le e B).2 bits) := by
        unfold A₀ tableauCoinOutput
        dsimp only
        split_ifs <;> simp_all
      change (PMF.uniformOfFintype (Fin s → Fin L → Bool)).prob {bits |
        ¬ writtenTableauAccept p b (writeCells A) x hg e f B
          ((writtenTableauSketch p b (writeCells A) x hg.2.le e B).2 bits)} ≤ (1/2 : ℝ) at half
      simpa only [none] using half
    rw [← equ, PMF.pr_map] at h
    exact h
  · rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]

set_option maxHeartbeats 1300000 in
/-- Every successful program answer is the actual empirical covariance of
a batch satisfying the two intrinsic sketch bounds. This is independent
of the law of the supplied bits. -/
theorem tableauCoinTrial_sure
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g)) (b : ℚ) (hb : 0 < b)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (X : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) F)
    (matrix : B.map θ.equivFun.symm = X.submatrix e e)
    (answers : AllowedAnswers SamplingAndCoins) :
    let s := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
    (tableauCoinTrial p b (writeCells A) x hg e f B).Sure answers fun opt =>
      ∀ D, opt = some D → ∃ z : Fin s → SST ((2*j) • ω δ g) → F,
        D.map θ.equivFun.symm = (tableauCovariance z).submatrix e e ∧
          IsTableauSketch (calculus U hg j) b X z := by
  classical
  let s := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
  let C := calculus U hg j
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  dsimp only
  intro opt out D ok
  obtain ⟨bits, _, hout⟩ := Alg.out_bind.mp out
  have proved := (Alg.out_step.mp hout).symm.trans ok
  unfold tableauCoinOutput at proved
  dsimp only at proved
  let rows := (writtenTableauSketch p b (writeCells A) x hg.2.le e B).2
    (fun i l => bits (finProdFinEquiv (i,l)))
  let z (l : Fin s) (q : SST ((2*j) • ω δ g)) := θ.equivFun.symm (rows l (e.symm q))
  change (open Classical in if writtenTableauAccept p b (writeCells A) x hg e f B rows
    then some (periodMeanSq (periodMultiplicationTable p (readPeriodCells n (writeCells A))) rows)
    else none) = some D at proved
  split_ifs at proved with accepted
  · have D_eq := Option.some.inj proved
    rw [readPeriodCells_write] at D_eq
    have test := (writtenTableauAccept_iff hz pres size realField x U hx v₀ hg e f b B X matrix rows).1 accepted
    have hs := (sketchBatchSize_spec n (3*C.nZ) C.t C.cStar (Rat.cast_pos.2 hb)).1
    have hρsq := (sketchRoundLoss_spec C.t C.cStar hs hb).2.1
    refine ⟨z, ?_, isTableauSketch_of_accept C (valid_calculus U hg j hj) hb hρsq X z test.1 test.2⟩
    rw [← D_eq]
    have obs := periodMeanSq_eq hz pres size rows
    dsimp only at obs
    rw [obs]
    apply Matrix.ext
    intro i l
    simp only [tableauCovariance, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply,
      sqf, Matrix.vecMulVec_apply, z, Equiv.symm_apply_apply]

end PrimeFiltration.OneField
