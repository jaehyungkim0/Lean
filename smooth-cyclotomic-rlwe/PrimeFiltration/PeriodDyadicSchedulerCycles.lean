import PrimeFiltration.PeriodDyadicSchedulerHandler
import PrimeFiltration.PeriodDyadicModelFast
import PrimeFiltration.PeriodSchedulerDeterminantTable
import PrimeFiltration.PeriodSchedulerSlack

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Module NumberField Matrix RankOne

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} {A : Fin (n+1) → Finset (ZMod p)} [IsTotallyReal F]

/-- Initialize both written tables and execute the two-stage iteration with
the actual period-coordinate root and improvement routines. -/
noncomputable def periodDyadicSchedulerCycles [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (periodCalibration p (n+1), δ, η))
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat)
    (A : Fin (n+1) → Finset (ZMod p)) (planeScale : ℚ) :
    let P := periodSchedulerSetting h
    let N := periodCalibration p (n+1)
    let Θ := periodSchedulerTheta p (n+1) δ η
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let R := periodDyadicSchedulerKit θ U.lat p N P.M Θ T x
    Alg (WrittenImprovementSig (n+1)) (R.Tab P.D × (List R.Sub × R.Tab P.D)) := by
  intro P N Θ T R
  let callΘ := periodSchedulerCallTheta p (n+1) δ η
  let V : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := .of (periodSharpRows p (n+1) (writeCells A))
  let W : List R.Sub := [writtenSaturatedZero θ U.lat, writtenSaturatedWhole θ x U.lat hx]
  exact ((periodDeterminantCalls p P.D T V x).retry.inl).bind fun entries =>
    (Alg.step [] ((periodDeterminantTable T x entries : R.Tab P.D),
      (periodInitialTable T x : R.Tab P.D), W, periodInitialSlack T x)).bind fun (O,C,W,a) =>
    ((cycles (R := R) (D := P.D) P.M η O C W a).subst
      (periodDyadicSchedulerHandler θ U.lat p N P.M Θ callΘ T (writeCells A) x planeScale)).bind fun r =>
      pure (O,r)

set_option maxHeartbeats 5500000 in
theorem periodDyadicSchedulerCycles_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (periodCalibration p (n+1), δ, η))
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ periodSchedulerCallTheta p (n+1) δ η)
    (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery (periodSchedulerCallTheta p (n+1) δ η) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ (periodSchedulerCallTheta p (n+1) δ η)
        (periodSchedulerCallTheta_pow h) planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (answers : AllowedAnswers (WrittenImprovementSig (n+1))) :
    let P := periodSchedulerSetting h
    let callΘ := periodSchedulerCallTheta p (n+1) δ η
    let X := periodDyadicShapeModel P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
    (periodDyadicSchedulerCycles h U x hx A planeScale).Abides answers
      (WrittenImprovementCalls p callΘ (periodSchedulerSamplingRank (n+1) δ P.D))
      (fun r => X.Inv r.1 r.2.2 r.2.1 (η / (4*tau δ)) ∧ X.Roots r.2.2) := by
  intro P callΘ X
  let Θ := periodSchedulerTheta p (n+1) δ η
  let N := periodCalibration p (n+1)
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let R := periodDyadicSchedulerKit θ U.lat p N P.M Θ T x
  let V : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := .of (periodSharpRows p (n+1) (writeCells A))
  let W : List R.Sub := [writtenSaturatedZero θ U.lat, writtenSaturatedWhole θ x U.lat hx]
  let C : R.Tab P.D := periodInitialTable T x
  let a := periodInitialSlack T x
  let run := periodDyadicSchedulerHandler θ U.lat p N P.M Θ callΘ T (writeCells A) x planeScale
  let cap := periodSchedulerSamplingRank (n+1) δ P.D
  let ok := WrittenImprovementCalls (n := n+1) p callΘ cap
  have det := (periodDeterminantCalls_spec P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
    (fun q => answers (.inl q))).1
  have dcap : n+1 ≤ cap := Nat.le_mul_of_pos_right _ (by positivity)
  have pre : ((periodDeterminantCalls p P.D T V x).retry.inl).Abides answers ok
      (fun entries => X.Ones (periodDeterminantTable T x entries)) := by
    apply Alg.Abides.inl
    exact ⟨Alg.Sure.retry fun y ho => det.sure _ ho y rfl,
      det.asks.retry.mono fun q => OnInstance.mono dcap q⟩
  have handlers := periodDyadicSchedulerHandler_abides h hz pres size realField U x hx v₀ lo hi laws failure plane accurate answers
  let finish (entries : List ((Fin (n+1) → ℚ) × ℚ)) :
      Alg (WrittenImprovementSig (n+1)) (R.Tab P.D × (List R.Sub × R.Tab P.D)) :=
    (Alg.step [] ((periodDeterminantTable T x entries : R.Tab P.D), C, W, a)).bind fun (O,C,W,a) =>
      ((cycles (R := R) (D := P.D) P.M η O C W a).subst run).bind fun r => pure (O,r)
  change (((periodDeterminantCalls p P.D T V x).retry.inl).bind finish).Abides answers ok _
  refine pre.bind fun entries ones => ?_
  apply Alg.Abides.step_bind
  let O : R.Tab P.D := periodDeterminantTable T x entries
  obtain ⟨init,first⟩ := periodInitialTable_inv P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
    (periodInitialSlack_near hz pres size U x hx) O ones
  have inv : X.Inv O C W a :=
    ⟨⟨init.ones,init.family,init.bot,init.top,init.le,init.slack⟩,init.term,init.increasing⟩
  let trim := PeriodSchedulerTrim p T x
  have execution : (cycles (R := R) (D := P.D) P.M η O C W a).Abides (X.tidy trim)
      (Sum.elim (X.DescIn a) X.RootOk)
      (fun r => X.Inv O r.2 r.1 (η / (4*tau δ)) ∧ X.Roots r.2) :=
    ⟨fun r out => inv.cycles_sure Const.boot_good first r (out.mono (X.tidy_le trim)),
      fun q asked => inv.cycles_asks Const.boot_good q (asked.mono (X.tidy_le trim))⟩
  have actual := execution.subst (h := run) fun q hq => by
    apply handlers q
    cases q
    · exact hq.ok
    · exact hq
  exact actual.bind fun r result => .pure result

end PrimeFiltration.OneField
