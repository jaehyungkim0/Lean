import PrimeFiltration.PeriodTidyImprovement
import PrimeFiltration.PeriodSchedulerCallTheta
import PrimeFiltration.PeriodSchedulerRoot

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Square Module NumberField

variable {n δ : ℕ} {F : Type} [Field F] [NumberField F]

/-- The written scheduler kit with its computed degree polygon. -/
noncomputable abbrev periodDyadicSchedulerKit [Part3.Apps] [Pow2Rule]
    (θ : Basis (Fin n) ℚ F) (U : HermitianLattice F (Fin δ)) (p N M Θ : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ) : Kit δ :=
  periodDyadicShapeKit p T x (WrittenSaturated θ U) WrittenSaturated.rank
    (fun W => writtenDegreeCorners T x.2 (W.map Subtype.val)) (periodPolygonBound n N δ M Θ)

/-- Execute a square-root or improvement request, retrying its written
trial until an accepted answer is available. -/
noncomputable def periodDyadicSchedulerHandler [Part3.Apps] [Pow2Rule]
    (θ : Basis (Fin n) ℚ F) (U : HermitianLattice F (Fin δ)) (p N M Θ callΘ : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (planeScale : ℚ) :
    let R := periodDyadicSchedulerKit θ U p N M Θ T x
    ∀ q : (R.descSig ⊞ R.rootSig).Query, Alg (WrittenImprovementSig n) ((R.descSig ⊞ R.rootSig).Answer q) := by
  classical
  intro R q
  cases q with
  | inl q =>
    let g := q.1.1
    let j := q.1.2
    let init := q.2.1
    let children := q.2.2.1
    let target := q.2.2.2
    change Alg (WrittenImprovementSig n)
      (WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω δ g)) ⊕ WrittenSaturated θ U)
    exact if hg : g ∈ Set.Ioo 0 δ then
      Alg.retry ((periodSchedulerImprovementRaw (j := j) hg p callΘ cells x planeScale target init children).bind
        fun o => Alg.step [] (o.bind (periodTidyImprovementReply θ U p T x ((2*j) • ω δ g))))
    else pure (.inl init)
  | inr q => exact (Alg.retry (periodSchedulerRoot p cells x q.1 q.2)).inl

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F₀ : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F₀} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F₀]

set_option maxHeartbeats 2500000 in
theorem periodDyadicSchedulerHandler_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (periodCalibration p n, δ, η))
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F₀ θ A)
    (size : ∀ i, (A i).card = finrank F₀ K)
    (realField : ∀ w : F₀ →+* ℂ, ∃ v : F₀ →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F₀ (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F₀)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ periodSchedulerCallTheta p n δ η)
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery (periodSchedulerCallTheta p n δ η) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ (periodSchedulerCallTheta p n δ η)
        (periodSchedulerCallTheta_pow h) planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (answers : AllowedAnswers (WrittenImprovementSig n)) :
    let P := periodSchedulerSetting h
    let N := periodCalibration p n
    let Θ := periodSchedulerTheta p n δ η
    let callΘ := periodSchedulerCallTheta p n δ η
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let R := periodDyadicSchedulerKit θ U.lat p N P.M Θ T x
    let X := periodDyadicShapeModel P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
    ∀ q : (R.descSig ⊞ R.rootSig).Query, Sum.elim X.DescOk X.RootOk q →
      (periodDyadicSchedulerHandler θ U.lat p N P.M Θ callΘ T (writeCells A) x planeScale q).Abides
        answers (WrittenImprovementCalls p callΘ (periodSchedulerSamplingRank n δ P.D))
        (X.tidy (PeriodSchedulerTrim p T x) q) := by
  intro P N Θ callΘ T R X q input
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hn : 0 < n := by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos
  have dyadic : IsPow2 (callΘ : ℚ) := periodSchedulerCallTheta_pow h
  cases q with
  | inl q =>
    rcases q with ⟨⟨g,j⟩,init,children,target⟩
    have valid (ok : X.DescOk ⟨(g,j),init,children,target⟩) : g ∈ Set.Ioo 0 δ := ⟨ok.pos,ok.lt⟩
    let base := periodComputedShapeModel P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
    have inBase (ok : X.DescOk ⟨(g,j),init,children,target⟩) : base.DescOk ⟨(g,j),init,children,target⟩ :=
      ⟨ok.pos,ok.lt,ok.four_le,ok.le,ok.maj,ok.pieces,ok.pow,ok.hyp⟩
    have ask (ok : X.DescOk ⟨(g,j),init,children,target⟩) :=
      periodTidyImprovement_abides (D := periodSchedulerSamplingRank n δ P.D) P (periodSchedulerSetting_cQ h)
        (periodSchedulerCallTheta_twice h).le (periodSchedulerCallTheta_ge_one h) hz pres size realField U x hx v₀
        (valid ok) init children target (periodSchedulerCallTheta_budget h hp hn ok.four_le ok.le)
        lo hi dyadic laws failure plane accurate
        (periodSchedulerSamplingRank_le (D := P.D) (by
          rw [cols_smul, cols_ω ok.pos ok.lt.le, mul_one]
          exact ok.le.trans (by omega)))
        (fun a => periodSchedulerSamplingRank_le (D := P.D) ((cols_nuOf_le ok.pos ok.lt (mem_Pset.1 a.2).1).trans (by
          have z := ok.le
          change 2*j ≤ P.D at z
          omega))) answers (inBase ok)
    have ok : X.DescOk ⟨(g,j),init,children,target⟩ := input
    constructor
    · intro a out
      have h₀ := Alg.out_retry.1 (by
        simpa only [periodDyadicSchedulerHandler, dite_eq_left (valid ok), id_eq] using! out)
      have result := (ask ok).1.sure (some a) h₀ a rfl
      exact ⟨fun _ => result.1 (inBase ok), result.2⟩
    · simpa only [periodDyadicSchedulerHandler, dite_eq_left (valid ok), id_eq] using! (ask ok).1.asks.retry
  | inr q =>
    rcases q with ⟨ν,children⟩
    have ask (ok : X.RootOk ⟨ν,children⟩) :=
      periodSchedulerRoot_spec P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀ ν children
        (fun a => periodSchedulerSamplingRank_le (D := P.D) ((cols_shape_le a).trans (by
          have cols := ok.2.1
          change 2 * ν.cols ≤ P.D at cols
          omega))) (fun q => answers (.inl q)) ok
    have ok : X.RootOk ⟨ν,children⟩ := input
    constructor
    · intro a out
      have s := Alg.out_retry.1 (Alg.out_inl.1 out)
      refine ⟨(ask ok).1.sure _ s a rfl, ?_⟩
      simpa only [periodSchedulerRoot, readPeriodCells_write] using
        writtenSquare_tidy p (writeCells A) x children (fun q => answers (.inl q)) a s
    · exact Alg.Asks.inl (ask ok).1.asks.retry

end PrimeFiltration.OneField
