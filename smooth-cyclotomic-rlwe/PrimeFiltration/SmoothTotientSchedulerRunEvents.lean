import PrimeFiltration.SmoothTotientSchedulerHandlerEvents
import PrimeFiltration.PeriodDyadicEventBudget

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Module NumberField Matrix OneField RankOne
open scoped ENNReal

variable {p cap n δ : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} [IsTotallyReal F]
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 5400000 in
theorem smoothSchedulerRun_events
    {η : ℚ} (h : ParOk (primePowerCalibration cap p (n+1), δ, η))
    (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ (v : Place F) j, |v (θ j)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ primePowerCallTheta cap p (n+1) δ η)
    (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery (primePowerCallTheta cap p (n+1) δ η) t),
      μ.prob {reply | ¬WrittenPlaneReply.Correct θ (primePowerCallTheta cap p (n+1) δ η)
        (primePowerCallTheta_pow h) planeScale t reply} ≤ failure)
    (accurate : failure ≤ 1/32) :
    let P := setting h
    let N := primePowerCalibration cap p (n+1)
    let Θ := thetaOf N δ P.D
    let R := smoothSchedulerKit θ U.lat ((n+1)*p) N P.M Θ T one x
    let a := periodInitialSlack T x
    let gap := ⌈2 * max 0 ((a : ℝ) + P.c 2 + P.cQ + 2)⌉₊
    (smoothSchedulerRun h U x hx D₀ T one planeScale).events (gauss.add laws) ≤
      periodDeterminantEventBound p (n+1) P.D +
        periodCyclesEventBound (n+1) δ P.D (P.left a) (R.shapes P.D).length gap := by
  intro P N Θ R a gap
  let row (v : Place F) : ∑ j, |v (θ j)| ≤ (((n+1)*p : ℕ) : ℝ) :=
    (Finset.sum_le_sum (fun j _ => short v j)).trans_eq (by simp [Nat.cast_mul])
  let X := smoothSchedulerComparisonModel (p := p) P rfl row B hB hT one hOne U x hx v₀
  let trim := TableSchedulerTrim ((n+1)*p) T one x
  let W : List R.Sub := [writtenSaturatedZero θ U.lat, writtenSaturatedWhole θ x U.lat hx]
  let C : R.Tab P.D := tableInitialTable T one x
  let O (entries : List ((Fin (n+1) → ℚ) × ℚ)) : R.Tab P.D := smoothDeterminantTable T one x entries
  let serve := smoothSchedulerHandler (θ := θ) h U x D₀ T one planeScale
  let L := gauss.add laws
  let pre := smoothDeterminantCalls p P.D T one x
  have det := smoothDeterminantCalls_spec P rfl hz B hB short degree hT one hOne U x hx v₀
    (fun q => L.ans (.inl q))
  have initCost : pre.retry.inl.events L ≤ (periodDeterminantEventBound p (n+1) P.D : ℝ≥0∞) := by
    unfold Alg.events
    rw [Alg.wp_inl]
    change pre.retry.events gauss ≤ _
    have u := events_retry_half (smoothDeterminantCalls_events p P.D T one x gauss)
      (det.2.trans (by norm_num))
    simpa only [periodDeterminantEventBound, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using! u
  have checked := smoothSchedulerHandler_sure h hz B hB short degree D₀ cols hT one hOne U x hx v₀ lo hi
    laws failure plane accurate L.ans
  have sure : ∀ q, (serve q).Sure L.ans (X.ans q) := by
    intro q y out
    cases q with
    | inl q =>
      intro ok
      exact (checked (.inl q) ok y out).1 ok
    | inr q =>
      intro ok
      exact (checked (.inr q) ok y out).1 ok
  have request := smoothSchedulerHandler_events (a := a) h hz B hB short degree D₀ cols hT one hOne U x hx v₀
    lo hi laws failure plane accurate
  have body entries (out : pre.retry.inl.Out L.ans entries) :
      ((cycles (R := R) (D := P.D) P.M η (O entries) C W a).subst serve).events L ≤
        (periodCyclesEventBound (n+1) δ P.D (P.left a) (R.shapes P.D).length gap : ℝ≥0∞) := by
    have ones := det.1.sure _ (Alg.out_retry.1 (Alg.out_inl.1 out)) entries rfl
    obtain ⟨init,_⟩ := tableInitialTable_inv P rfl row B hB hT one hOne U x hx v₀
      (primePowerInitialSlack_near hT B hB U x hx) (O entries) ones
    have inv : X.Inv (O entries) C W a :=
      ⟨⟨init.ones,init.family,init.bot,init.top,init.le,init.slack⟩,init.term,init.increasing⟩
    have count := inv.cycles_wp Const.boot_good sure (L.good 1) request
      (inv.counts_enter Const.boot_good sure) (inv.counts_again Const.boot_good sure)
    refine count.trans ?_
    have again : ((δ + 1 - W.length : ℕ) : ℝ≥0∞) + 1 ≤ δ + 2 := by
      exact_mod_cast (show δ + 1 - W.length + 1 ≤ δ + 2 by omega)
    unfold periodCyclesEventBound
    push_cast
    gcongr <;> norm_num [W]
  unfold smoothSchedulerRun smoothSchedulerCycles
  dsimp only
  refine Alg.wp_bind_le (L.good 1) initCost ?_
  intro entries out
  simp only [Alg.wp_bind (t := Alg.step ..), Alg.wp_step]
  have cost := Alg.wp_bind_le (r' := 0) (L.good 1) (body entries out)
    (k := fun result => pure (O entries,result)) (fun _ _ => le_rfl)
  rw [add_zero] at cost
  dsimp only [serve,O,C,W,a,L,R,P,Alg.events] at cost
  unfold smoothSchedulerHandler at cost
  convert cost using 4
  funext q
  cases q <;> rfl

end PrimeFiltration
