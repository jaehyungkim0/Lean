import PrimeFiltration.SmoothTotientSchedulerHandlerFeas
import PrimeFiltration.SmoothTotientImprovementRequestEvents
import PrimeFiltration.SmoothTotientDeterminantEvents
import PrimeFiltration.PeriodDyadicEventBudget

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Square Module NumberField Matrix OneField RankOne
open scoped ENNReal

variable {p cap n δ : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} [IsTotallyReal F]
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 5400000 in
theorem smoothSchedulerHandler_events
    {η a : ℚ} (h : ParOk (primePowerCalibration cap p (n+1), δ, η))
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
    let row (v : Place F) : ∑ j, |v (θ j)| ≤ (((n+1)*p : ℕ) : ℝ) :=
      (Finset.sum_le_sum (fun j _ => short v j)).trans_eq (by simp [Nat.cast_mul])
    let X := smoothSchedulerComparisonModel (p := p) P rfl row B hB hT one hOne U x hx v₀
    let gap := (a : ℝ) + P.c 2 + P.cQ + 2
    ∀ q : (R.descSig ⊞ R.rootSig).Query, Sum.elim (X.DescIn a) X.RootOk q →
      (smoothSchedulerHandler h U x D₀ T one planeScale q).events (gauss.add laws) ≤
        periodSchedulerRequestEventBound (n+1) δ P.D ⌈2 * max 0 gap⌉₊ := by
  intro P N Θ R row X gap q hq
  let Q := primePowerCallTheta cap p (n+1) δ η
  let k := ⌈2 * max 0 gap⌉₊
  let cap := periodSchedulerSamplingRank (n+1) δ P.D
  let L := gauss.add laws
  have hp := NeZero.pos p
  have hn := Nat.succ_pos n
  change _ ≤ (periodSchedulerRequestEventBound (n+1) δ P.D k : ℝ≥0∞)
  cases q with
  | inr q =>
    rcases q with ⟨ν, children⟩
    have valid : X.RootOk ⟨ν,children⟩ := hq
    have dim : writtenShapeRank ν*(n+1) ≤ cap :=
      periodSchedulerSamplingRank_le (D := P.D) ((Nat.le_mul_of_pos_left _ two_pos).trans
        (valid.2.1.trans (Nat.le_mul_of_pos_left _ two_pos)))
    have r : Fintype.card (Path ν ν) ≤ cap := by
      refine (Path.card_le _ _).trans ?_
      rw [← writtenShapeRank_eq_dimV]
      exact (Nat.le_mul_of_pos_right _ hn).trans dim
    have caps (a : Path ν ν) : writtenShapeRank a.shape*(n+1) ≤ cap :=
      periodSchedulerSamplingRank_le (D := P.D) ((cols_shape_le a).trans (by
        have bound := valid.2.1
        change 2*ν.cols ≤ P.D at bound
        omega))
    have fail := (smoothSchedulerRoot_spec P rfl hz B hB short degree hT one hOne U x hx v₀
      ν children caps ⊤ valid).2
    have calls := smoothSquare_events p T one x (Enumeration.equiv (SST ν))
      (fun a : Path ν ν => Enumeration.equiv (SST a.shape))
      (fun a => ((children a).1, (children a).2.1)) (fun a => (children a).2.2) gauss
    have h₀ := events_retry_half calls (fail.trans (by norm_num))
    have cost : (Alg.retry (smoothSchedulerRoot p T one x ν children)).inl.events L ≤
        (2 * (1 + periodRoundingEventBound cap) : ℕ) := by
      simp only [Alg.events, Alg.wp_inl]
      change (Alg.retry (smoothSchedulerRoot p T one x ν children)).events gauss ≤ _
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
    let raw := smoothSchedulerImprovementRaw hg p Q D₀ T one x planeScale target init children
    let trial := raw.bind fun o => Alg.step [] (o.bind (smoothTidyImprovementReply θ U.lat ((n+1)*p) T one x ν))
    obtain ⟨c,count⟩ := smoothCallTheta_budget (g := g) hp hn degree h ok.four_le ok.le
    have dim : writtenShapeRank ν*(n+1) ≤ cap :=
      periodSchedulerSamplingRank_le (D := P.D) (by
        rw [show ν.cols = 2*j by simp [ν, cols_smul, cols_ω hg.1 hg.2.le]]
        exact ok.le.trans (Nat.le_mul_of_pos_left _ two_pos))
    have parts (b : Pset δ g j) : writtenShapeRank (nuOf g (2*j) b.1)*(n+1) ≤ cap :=
      periodSchedulerSamplingRank_le (D := P.D) ((cols_nuOf_le hg.1 hg.2 (mem_Pset.1 b.2).1).trans
        (Nat.mul_le_mul_left 2 ok.le))
    let Y := tableComputedShapeModel P (m₁ := (n+1)*p) rfl row B hB hT one hOne U x hx v₀
    have yOk : Y.DescOk ⟨(g,j),init,children,target⟩ :=
      ⟨ok.pos,ok.lt,ok.four_le,ok.le,ok.maj,ok.pieces,ok.pow,ok.hyp⟩
    have dyadic := primePowerCallTheta_pow h
    have q1 : 1 ≤ Q := Nat.succ_le_iff.2 (by exact_mod_cast dyadic.pos)
    have prob : trial.prob L (· = none) ≤ 1/8 := (smoothTidyImprovement_abides P
      rfl (primePowerCallTheta_twice h).le q1 hz row B hB D₀ cols
      (fun v j => by rw [hB]; exact short v j) hT one hOne U x hx v₀ hg init children target c count lo hi
      dyadic laws failure plane accurate dim parts L.ans yOk).2
    have sp : 0 < init.2.2 := ok.maj.s_pos
    have tp : 0 < target := Rat.cast_pos.1 ok.pow.pos
    have large : 2 ≤ Q := by
      have low : 131072 ≤ 131072*(n+1)^3*p^2 :=
        (Nat.le_mul_of_pos_right _ (pow_pos hn 3)).trans (Nat.le_mul_of_pos_right _ (pow_pos hp 2))
      exact (by decide : 2 ≤ 131072^2).trans ((Nat.pow_le_pow_left low 2).trans count)
    have rawCost : raw.events L ≤
        ((k+2) * (1 + ((k+5) * (periodSchedulerRoundEventBound (n+1) δ P.D+1) + 1)) : ℕ) := by
      have found := smoothSchedulerImprovementRaw_events (p := p) (D := P.D) (Θ := Q) hg D₀ T one x planeScale target init children laws
        hn ok.le large sp tp valid.sub_le
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using! found
    have cost : trial.events L ≤
        ((k+2) * (1 + ((k+5) * (periodSchedulerRoundEventBound (n+1) δ P.D+1) + 1)) : ℕ) := by
      have e := Alg.wp_bind_le (r' := 0) (L.good 1) rawCost
        (k := fun o => Alg.step [] (o.bind (smoothTidyImprovementReply θ U.lat ((n+1)*p) T one x ν))) (fun _ _ => le_rfl)
      simpa only [add_zero] using! e
    have ret := events_retry_half cost (prob.trans (by norm_num))
    have out : trial.retry.events L ≤ periodSchedulerImprovementEventBound (n+1) δ P.D k := by
      simpa only [periodSchedulerImprovementEventBound, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        using! ret
    have total : trial.retry.events L ≤ (periodSchedulerRequestEventBound (n+1) δ P.D k : ℝ≥0∞) :=
      out.trans (Nat.cast_le.2 (Nat.le_add_left (periodSchedulerImprovementEventBound (n+1) δ P.D k) _))
    simpa only [smoothSchedulerHandler, smoothSchedulerDesc, dite_eq_left hg, id_eq, trial,raw,ν] using! total

end PrimeFiltration
