import PrimeFiltration.PeriodDyadicSchedulerEvents
import PrimeFiltration.PeriodDyadicHandlerEvents
import PrimeFiltration.PeriodDeterminantEvents

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Module NumberField Matrix RankOne
open scoped ENNReal

def periodDeterminantEventBound (p n D : ℕ) : ℕ :=
  let J := periodSeedDepth p n
  let B := 1 + J * (1 + ((J+1) * 2 + 1))
  2 * (1 + (1 + D * (1 + (((D+1).size+3) * (B+1) + 1))))

def periodCyclesEventBound (n δ D left shapes gap : ℕ) : ℕ :=
  (left+1) * ((δ+2)*(2+δ*(2+D)) + 2 + D*(2+shapes)) *
    (1 + periodSchedulerRequestEventBound n δ D gap)

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} {A : Fin (n+1) → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 3500000 in
/-- The actual initialized oracle scheduler has the stated bound on the
expected number of sampling calls, plane calls and loop rounds. -/
theorem periodDyadicSchedulerCycles_events [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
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
    (accurate : failure ≤ 1/32) :
    let P := periodSchedulerSetting h
    let N := periodCalibration p (n+1)
    let Θ := periodSchedulerTheta p (n+1) δ η
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let R := periodDyadicSchedulerKit θ U.lat p N P.M Θ T x
    let a := periodInitialSlack T x
    let gap := ⌈2 * max 0 ((a : ℝ) + P.c 2 + P.cQ + 2)⌉₊
    (periodDyadicSchedulerCycles h U x hx A planeScale).events (gauss.add laws) ≤
      periodDeterminantEventBound p (n+1) P.D +
        periodCyclesEventBound (n+1) δ P.D (P.left a) (R.shapes P.D).length gap := by
  intro P N Θ T R a gap
  let Q := periodSchedulerCallTheta p (n+1) δ η
  let X := periodDyadicShapeModel P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
  let V : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := Matrix.of (periodSharpRows p (n+1) (writeCells A))
  let W : List R.Sub := [writtenSaturatedZero θ U.lat, writtenSaturatedWhole θ x U.lat hx]
  let C : R.Tab P.D := periodInitialTable T x
  let O (entries : List ((Fin (n+1) → ℚ) × ℚ)) : R.Tab P.D := periodDeterminantTable T x entries
  let serve := periodDyadicSchedulerHandler θ U.lat p N P.M Θ Q T (writeCells A) x planeScale
  let L := gauss.add laws
  let pre := periodDeterminantCalls p P.D T V x
  have det := periodDeterminantCalls_spec P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
    (fun q => L.ans (.inl q))
  have initCost : pre.retry.inl.events L ≤ (periodDeterminantEventBound p (n+1) P.D : ℝ≥0∞) := by
    unfold Alg.events
    rw [Alg.wp_inl]
    change pre.retry.events gauss ≤ _
    have u := events_retry_half (periodDeterminantCalls_events p P.D T V x gauss)
      (det.2.trans (by norm_num))
    simpa only [periodDeterminantEventBound, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using! u
  have body entries (out : pre.retry.inl.Out L.ans entries) :
      ((cycles (R := R) (D := P.D) P.M η (O entries) C W a).subst serve).events L ≤
        (periodCyclesEventBound (n+1) δ P.D (P.left a) (R.shapes P.D).length gap : ℝ≥0∞) := by
    have ones := det.1.sure _ (Alg.out_retry.1 (Alg.out_inl.1 out)) entries rfl
    obtain ⟨init,_⟩ := periodInitialTable_inv P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
      (periodInitialSlack_near hz pres size U x hx) (O entries) ones
    have I : X.Inv (O entries) C W a :=
      ⟨⟨init.ones,init.family,init.bot,init.top,init.le,init.slack⟩,init.term,init.increasing⟩
    have bound := periodDyadicCycles_events h hz pres size realField U x hx v₀ lo hi laws failure plane accurate L I
      (periodDyadicSchedulerHandler_events (a := a) h hz pres size realField U x hx v₀ lo hi laws failure plane accurate)
    simpa only [periodCyclesEventBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using! bound
  unfold periodDyadicSchedulerCycles
  dsimp only
  refine Alg.wp_bind_le (L.good 1) initCost ?_
  intro entries out
  let b := (cycles (R := R) (D := P.D) P.M η (O entries) C W a).subst serve
  change (b.bind fun result => pure (O entries,result)).events L ≤ _
  have cost := Alg.wp_bind_le (r' := 0) (L.good 1) (body entries out)
    (k := fun result => pure (O entries,result)) (fun _ _ => le_rfl)
  rw [add_zero] at cost
  exact cost

end PrimeFiltration.OneField
