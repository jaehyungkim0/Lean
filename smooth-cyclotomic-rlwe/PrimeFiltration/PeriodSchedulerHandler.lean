import PrimeFiltration.PeriodSchedulerImprovementReply
import PrimeFiltration.PeriodSchedulerBudgets
import PrimeFiltration.PeriodSchedulerRoot

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Square Module NumberField

variable {n δ : ℕ} {F : Type} [Field F] [NumberField F]

/-- The written scheduler kit with its computed degree polygon. -/
noncomputable abbrev periodSchedulerKit [Part3.Apps] [Pow2Rule]
    (θ : Basis (Fin n) ℚ F) (U : HermitianLattice F (Fin δ)) (p N M Θ : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ) : Kit δ :=
  periodShapeKit p T x (WrittenSaturated θ U) WrittenSaturated.rank
    (fun W => writtenDegreeCorners T x.2 (W.map Subtype.val)) (periodPolygonBound n N δ M Θ)

/-- Execute a square-root or improvement request, retrying its written
trial until an accepted answer is available. -/
noncomputable def periodSchedulerHandler [Part3.Apps] [Pow2Rule]
    (θ : Basis (Fin n) ℚ F) (U : HermitianLattice F (Fin δ)) (p N M Θ : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (planeScale : ℚ) :
    let R := periodSchedulerKit θ U p N M Θ T x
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
      Alg.retry ((periodSchedulerImprovementRaw (j := j) hg p Θ cells x planeScale target init children).bind
        fun o => Alg.step [] (o.bind (periodSchedulerImprovementReply θ U)))
    else pure (.inl init)
  | inr q => exact (Alg.retry (periodSchedulerRoot p cells x q.1 q.2)).inl

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F₀ : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F₀} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F₀]

set_option maxHeartbeats 2500000 in
theorem periodSchedulerHandler_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (periodCalibration p n, δ, η))
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F₀ θ A)
    (size : ∀ i, (A i).card = finrank F₀ K)
    (realField : ∀ w : F₀ →+* ℂ, ∃ v : F₀ →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F₀ (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F₀)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ periodSchedulerTheta p n δ η)
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery (periodSchedulerTheta p n δ η) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ (periodSchedulerTheta p n δ η)
        (by exact_mod_cast (periodSchedulerSetting_theta h).pow) planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (answers : AllowedAnswers (WrittenImprovementSig n)) :
    let P := periodSchedulerSetting h
    let N := periodCalibration p n
    let Θ := periodSchedulerTheta p n δ η
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let R := periodSchedulerKit θ U.lat p N P.M Θ T x
    let X := periodComputedShapeModel P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
    ∀ q : (R.descSig ⊞ R.rootSig).Query,
      (periodSchedulerHandler θ U.lat p N P.M Θ T (writeCells A) x planeScale q).Sure answers (X.ans q) ∧
      (Sum.elim X.DescOk X.RootOk q →
        (periodSchedulerHandler θ U.lat p N P.M Θ T (writeCells A) x planeScale q).Asks answers
          (WrittenImprovementCalls p Θ (periodSchedulerSamplingRank n δ P.D))) := by
  intro P N Θ T R X q
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hn : 0 < n := by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos
  have dyadic : IsPow2 (Θ : ℚ) := by exact_mod_cast (periodSchedulerSetting_theta h).pow
  cases q with
  | inl q =>
    rcases q with ⟨⟨g,j⟩,init,children,target⟩
    have valid (ok : X.DescOk ⟨(g,j),init,children,target⟩) : g ∈ Set.Ioo 0 δ := ⟨ok.pos,ok.lt⟩
    have ask (ok : X.DescOk ⟨(g,j),init,children,target⟩) :=
      periodSchedulerImprovement_abides (D := periodSchedulerSamplingRank n δ P.D) P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
        (valid ok) init children target (periodSchedulerImprovementBudget_proved h hp hn ok.four_le ok.le)
        lo hi dyadic laws failure plane accurate
        (periodSchedulerSamplingRank_le (D := P.D) (by
          rw [cols_smul, cols_ω ok.pos ok.lt.le, mul_one]
          exact ok.le.trans (by omega)))
        (fun a => periodSchedulerSamplingRank_le (D := P.D) ((cols_nuOf_le ok.pos ok.lt (mem_Pset.1 a.2).1).trans (by
          have z := ok.le
          change 2*j ≤ P.D at z
          omega))) answers ok
    constructor
    · intro a out ok
      have H := (ask ok).1.sure
      apply H (some a) _ a rfl ok
      apply Alg.out_retry.1
      simpa only [periodSchedulerHandler, dite_eq_left (valid ok), id_eq] using! out
    · intro ok
      simpa only [periodSchedulerHandler, dite_eq_left (valid ok), id_eq] using! (ask ok).1.asks.retry
  | inr q =>
    rcases q with ⟨ν,children⟩
    have ask (ok : X.RootOk ⟨ν,children⟩) :=
      periodSchedulerRoot_spec P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀ ν children
        (fun a => periodSchedulerSamplingRank_le (D := P.D) ((cols_shape_le a).trans (by
          have cols := ok.2.1
          change 2 * ν.cols ≤ P.D at cols
          omega))) (fun q => answers (.inl q)) ok
    constructor
    · intro a out ok
      have s := Alg.out_retry.1 (Alg.out_inl.1 out)
      exact (ask ok).1.sure _ s a rfl ok
    · intro ok
      exact Alg.Asks.inl (ask ok).1.asks.retry

end PrimeFiltration.OneField
