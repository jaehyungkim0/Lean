import PrimeFiltration.PeriodComputedShapeModel
import PrimeFiltration.PeriodSchedulerCalibration
import PrimeFiltration.PeriodDeterminantPowerDescent
import PrimeFiltration.PeriodNormReindexReflect

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField RankOne
open scoped ENNReal

/-- Write the scalar determinant form and its comparison in tableau coordinates. -/
noncomputable def periodSchedulerDeterminantEntry {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n δ) (k : ℕ) (a : (Fin n → ℚ) × ℚ) :
    WrittenNormalizedMajorant n (writtenShapeRank (k • ω δ δ)) :=
  let b := periodPowerMajorizedTriple T ((writtenDeterminantUniform T x).2 0 0) k a
  (fun _ _ => b.1, fun _ _ => b.2.1, b.2.2)

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} {A : Fin (n+1) → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 1850000 in
theorem periodSchedulerDeterminantEntry_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℝ} {Θ : ℚ} (P : Setting Const.boot (periodCalibration p (n+1)) δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (k : ℕ) (answers : AllowedAnswers SamplingAndCoins) :
    let X := periodComputedShapeModel P calibration hz pres size realField U x hx v₀
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let D : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := .of (periodSharpRows p (n+1) (writeCells A))
    let run := writtenDeterminantPowerDescent p T D x k
    run.Abides answers (OnInstance (n+1)) (fun out => ∀ a ∈ out,
      let e := periodSchedulerDeterminantEntry T x k a
      X.Maj (ν := k • ω δ δ) e ∧
        X.lb (ν := k • ω δ δ) e ≤ 2 * k * U.lat.degree.deg ⊤ + cphi (periodCalibration p (n+1))) ∧
      run.prob gauss (· = none) ≤ 1/2 := by
  intro X T D run
  let ν := k • ω δ δ
  let e := (uniformDeterminantCoordinate δ k).symm
  let S := reindexNLat (U.weylN ν) e
  have hd := two_pos.trans_le P.two_le_δ
  obtain ⟨spec, failure⟩ := writtenDeterminantPowerDescent_spec hz pres size realField v₀ x U hx hd k answers
  refine ⟨⟨?_,spec.asks⟩,failure⟩
  intro out hOut a ha
  obtain ⟨pos, line, major, log⟩ := spec.sure out hOut a ha
  let b := periodSchedulerDeterminantEntry T x k a
  let dec := (decodeWeylMajorant θ ⟨ν,b⟩).2
  let h := (writtenDeterminantUniform T x).2 0 0
  let q := periodPowerMajorizedTriple T h k a
  have one : (reindexMForm dec e) =
      (⟨formMatrix (θ.equivFun.symm q.1), formMatrix (θ.equivFun.symm q.2.1), q.2.2⟩ : MForm F (Fin 1)) := by
    rfl
  have sat : S.toHermitianLattice = powerLine (∏ j, U.ideal j) (θ.equivFun.symm h) pos k := line
  have quality := periodPowerMajorized_isMajorized hz pres size (∏ j, U.ideal j) h pos k S sat a major
  refine ⟨reindexNLat_isMajorized_reflect (U.weylN ν) e dec (one.symm ▸ quality), ?_⟩
  change Real.log (a.2 : ℝ) ≤ 2 * k * U.lat.deg + cphi (periodCalibration p (n+1))
  linarith only [log, periodDeterminantLoss_calibration (Fact.out : p.Prime).pos (Nat.succ_pos n)]

end PrimeFiltration.OneField
