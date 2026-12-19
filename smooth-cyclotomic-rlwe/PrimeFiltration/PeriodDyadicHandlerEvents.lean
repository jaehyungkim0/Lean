import PrimeFiltration.PeriodDyadicSchedulerHandler
import PrimeFiltration.PeriodImprovementRequestEvents
import PrimeFiltration.PeriodSchedulerRootEvents

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Square Module NumberField Matrix
open scoped ENNReal

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

def periodSchedulerRequestEventBound (n δ D k : ℕ) : ℕ :=
  let r := periodSchedulerSamplingRank n δ D
  2 * (1 + periodRoundingEventBound r) + periodSchedulerImprovementEventBound n δ D k

set_option maxHeartbeats 4200000 in
theorem periodDyadicSchedulerHandler_events [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η a : ℚ} (h : ParOk (periodCalibration p n, δ, η))
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ periodSchedulerCallTheta p n δ η)
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery (periodSchedulerCallTheta p n δ η) t),
      μ.prob {b | ¬WrittenPlaneReply.Correct θ (periodSchedulerCallTheta p n δ η)
        (periodSchedulerCallTheta_pow h) planeScale t b} ≤ failure)
    (accurate : failure ≤ 1/32) :
    let P := periodSchedulerSetting h
    let N := periodCalibration p n
    let Θ := periodSchedulerTheta p n δ η
    let Q := periodSchedulerCallTheta p n δ η
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let R := periodDyadicSchedulerKit θ U.lat p N P.M Θ T x
    let X := periodDyadicShapeModel P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
    let B := (a : ℝ) + P.c 2 + P.cQ + 2
    ∀ q : (R.descSig ⊞ R.rootSig).Query, Sum.elim (X.DescIn a) X.RootOk q →
      (periodDyadicSchedulerHandler θ U.lat p N P.M Θ Q T (writeCells A) x planeScale q).events (gauss.add laws) ≤
        periodSchedulerRequestEventBound n δ P.D ⌈2 * max 0 B⌉₊ := by
  intro P N Θ Q T R X B q hq
  let k := ⌈2 * max 0 B⌉₊
  let cap := periodSchedulerSamplingRank n δ P.D
  let L := gauss.add laws
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hn : 0 < n := by
    rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]
    exact finrank_pos
  change _ ≤ (periodSchedulerRequestEventBound n δ P.D k : ℝ≥0∞)
  cases q with
  | inr q =>
    rcases q with ⟨ν, children⟩
    have valid : X.RootOk ⟨ν,children⟩ := hq
    have dim : writtenShapeRank ν*n ≤ cap :=
      periodSchedulerSamplingRank_le (D := P.D) ((Nat.le_mul_of_pos_left _ two_pos).trans
        (valid.2.1.trans (Nat.le_mul_of_pos_left _ two_pos)))
    have r : Fintype.card (Path ν ν) ≤ cap := by
      refine (Path.card_le _ _).trans ?_
      rw [← writtenShapeRank_eq_dimV]
      exact (Nat.le_mul_of_pos_right _ hn).trans dim
    have h₀ := periodSchedulerRoot_retry_events P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
      ν children valid
    have cost : (Alg.retry (periodSchedulerRoot p (writeCells A) x ν children)).inl.events L ≤
        (2 * (1 + periodRoundingEventBound cap) : ℕ) := by
      simp only [Alg.events, Alg.wp_inl]
      change (Alg.retry (periodSchedulerRoot p (writeCells A) x ν children)).events gauss ≤ _
      refine h₀.trans ?_
      unfold periodRoundingEventBound
      push_cast
      gcongr
    exact cost.trans (Nat.cast_le.2 (Nat.le_add_right ..))
  | inl q =>
    rcases q with ⟨⟨g,j⟩,init,children,target⟩
    have valid : X.DescIn a ⟨(g,j),init,children,target⟩ := hq
    let ok := valid.ok
    let hg : g ∈ Set.Ioo 0 δ := ⟨ok.pos,ok.lt⟩
    let ν := (2*j) • ω δ g
    let raw := periodSchedulerImprovementRaw hg p Q (writeCells A) x planeScale target init children
    let trial := raw.bind fun o => Alg.step [] (o.bind (periodTidyImprovementReply θ U.lat p T x ν))
    have c : PeriodSchedulerImprovementBudget p n δ g j (writtenShapeRank ν) Q :=
      periodSchedulerCallTheta_budget h hp hn ok.four_le ok.le
    have dim : writtenShapeRank ν*n ≤ cap :=
      periodSchedulerSamplingRank_le (D := P.D) (by
        rw [show ν.cols = 2*j by simp [ν, cols_smul, cols_ω hg.1 hg.2.le]]
        exact ok.le.trans (Nat.le_mul_of_pos_left _ two_pos))
    have parts (b : Pset δ g j) : writtenShapeRank (nuOf g (2*j) b.1)*n ≤ cap :=
      periodSchedulerSamplingRank_le (D := P.D) ((cols_nuOf_le hg.1 hg.2 (mem_Pset.1 b.2).1).trans
        (Nat.mul_le_mul_left 2 ok.le))
    let Y := periodComputedShapeModel P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
    have yOk : Y.DescOk ⟨(g,j),init,children,target⟩ :=
      ⟨ok.pos,ok.lt,ok.four_le,ok.le,ok.maj,ok.pieces,ok.pow,ok.hyp⟩
    have prob : trial.prob L (· = none) ≤ 1/8 := (periodTidyImprovement_abides P
      (periodSchedulerSetting_cQ h) (periodSchedulerCallTheta_twice h).le (periodSchedulerCallTheta_ge_one h)
      hz pres size realField U x hx v₀ hg init children target c lo hi (periodSchedulerCallTheta_pow h) laws
      failure plane accurate dim parts L.ans yOk).2
    have sp : 0 < init.2.2 := ok.maj.s_pos
    have tp : 0 < target := Rat.cast_pos.1 ok.pow.pos
    have large : 2 ≤ Q := by
      have e := (periodImprovementBudget_of_large hp (finrank_pos (R := ℚ) (M := F)) (by
        simpa only [finrank_eq_card_basis θ, Fintype.card_fin] using c.count)).1
      omega
    have rawCost : raw.events L ≤
        ((k+2) * (1 + ((k+5) * (periodSchedulerRoundEventBound n δ P.D+1) + 1)) : ℕ) := by
      have found := periodSchedulerImprovementRaw_events (p := p) (D := P.D) (Θ := Q) hg (writeCells A) x planeScale target init children laws
        hn ok.le large sp tp valid.sub_le
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using! found
    have cost : trial.events L ≤
        ((k+2) * (1 + ((k+5) * (periodSchedulerRoundEventBound n δ P.D+1) + 1)) : ℕ) := by
      have e := Alg.wp_bind_le (r' := 0) (L.good 1) rawCost
        (k := fun o => Alg.step [] (o.bind (periodTidyImprovementReply θ U.lat p T x ν))) (fun _ _ => le_rfl)
      simpa only [add_zero] using! e
    have ret := events_retry_half cost (prob.trans (by norm_num))
    have out : trial.retry.events L ≤ periodSchedulerImprovementEventBound n δ P.D k := by
      simpa only [periodSchedulerImprovementEventBound, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        using! ret
    have total : trial.retry.events L ≤ (periodSchedulerRequestEventBound n δ P.D k : ℝ≥0∞) :=
      out.trans (Nat.cast_le.2 (Nat.le_add_left (periodSchedulerImprovementEventBound n δ P.D k) _))
    simpa only [periodDyadicSchedulerHandler, dite_eq_left hg, id_eq, trial,raw,ν] using! total

end PrimeFiltration.OneField
