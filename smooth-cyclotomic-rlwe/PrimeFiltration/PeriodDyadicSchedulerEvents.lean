import PrimeFiltration.PeriodDyadicSchedulerCycles
import QL.Text.Alg.Cost.Rounds

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Module NumberField Matrix RankOne
open scoped ENNReal

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 3000000 in
/-- Aggregate the local expected request costs using the two counters of
the scheduler. Only requests in the invariant's bounded-gap domain need
a uniform local estimate. -/
theorem periodDyadicCycles_events [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (periodCalibration p n, δ, η))
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ periodSchedulerCallTheta p n δ η)
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery (periodSchedulerCallTheta p n δ η) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ (periodSchedulerCallTheta p n δ η)
        (periodSchedulerCallTheta_pow h) planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (L : Laws (WrittenImprovementSig n)) {t : ℝ≥0∞} :
    let P := periodSchedulerSetting h
    let N := periodCalibration p n
    let Θ := periodSchedulerTheta p n δ η
    let Q := periodSchedulerCallTheta p n δ η
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let R := periodDyadicSchedulerKit θ U.lat p N P.M Θ T x
    let X := periodDyadicShapeModel P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
    let serve := periodDyadicSchedulerHandler θ U.lat p N P.M Θ Q T (writeCells A) x planeScale
    ∀ {a : ℚ} {O C : R.Tab P.D} {W : List R.Sub}, X.Inv O C W a →
      (∀ q, Sum.elim (X.DescIn a) X.RootOk q → (serve q).events L ≤ t) →
      ((cycles P.M η O C W a).subst serve).events L ≤
        (P.left a + 1) * ((δ + 2) * (2 + δ * (2 + P.D)) + 2 + P.D * (2 + (R.shapes P.D).length)) * (1 + t) := by
  intro P N Θ Q T R X serve a O C W inv cost
  have checked := periodDyadicSchedulerHandler_abides h hz pres size realField U x hx v₀ lo hi
    laws failure plane accurate L.ans
  have sure : ∀ q, (serve q).Sure L.ans (X.ans q) := by
    intro q y out
    cases q with
    | inl q =>
      intro ok
      exact (checked (.inl q) ok).sure y out |>.1 ok
    | inr q =>
      intro ok
      exact (checked (.inr q) ok).sure y out |>.1 ok
  have count := inv.cycles_wp Const.boot_good sure (L.good 1) cost
    (inv.counts_enter Const.boot_good sure) (inv.counts_again Const.boot_good sure)
  refine count.trans ?_
  have again : ((δ + 1 - W.length : ℕ) : ℝ≥0∞) + 1 ≤ δ + 2 := by
    exact_mod_cast (show δ + 1 - W.length + 1 ≤ δ + 2 by omega)
  gcongr

end PrimeFiltration.OneField
