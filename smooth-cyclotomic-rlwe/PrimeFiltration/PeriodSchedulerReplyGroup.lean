import PrimeFiltration.PeriodSchedulerCallTheta
import PrimeFiltration.PeriodSchedulerImprovement

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 3200000 in
/-- A group in a successful raw reply admits the saturation witness
used by the public scheduler. -/
theorem periodSchedulerImprovementRaw_group
    {η : ℚ} (h : ParOk (periodCalibration p n, δ, η))
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (enc : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (init : WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω δ g)))
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1)))
    (target : ℚ) {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ periodSchedulerCallTheta p n δ η)
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery (periodSchedulerCallTheta p n δ η) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ (periodSchedulerCallTheta p n δ η)
        (periodSchedulerCallTheta_pow h) planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (answers : AllowedAnswers (WrittenImprovementSig n)) :
    let P := periodSchedulerSetting h
    let X := periodComputedShapeModel P (periodSchedulerSetting_cQ h) hz pres size realField U x enc v₀
    let Q := periodSchedulerCallTheta p n δ η
    X.DescOk ⟨(g,j),init,children,target⟩ →
    ∀ Y, (periodSchedulerImprovementRaw hg p Q (writeCells A) x planeScale target init children).Out
      answers (some (.inr Y)) →
      ∃ W : U.lat.Saturated, Y.map (periodReadTableau θ (Equiv.refl _)) = W.1.restrictScalars ℤ := by
  intro P X Q valid Y out
  let Θ := periodSchedulerTheta p n δ η
  let c := 22 * Real.log (Q : ℚ)
  have q1 : (1 : ℝ) ≤ Q := by exact_mod_cast periodSchedulerCallTheta_ge_one h
  have c0 : 0 ≤ c := by
    unfold c
    push_cast
    exact mul_nonneg (by norm_num) (Real.log_nonneg q1)
  have le : c ≤ P.cQ := by
    rw [periodSchedulerSetting_cQ h]
    unfold c
    push_cast
    have eq : (2 : ℝ)*Q = Θ := by exact_mod_cast periodSchedulerCallTheta_twice h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by norm_num)
  let P' : Setting Const.boot (periodCalibration p n) δ η :=
    { P with cQ := c, cQ_nonneg := c0, cQ_le := le.trans P.cQ_le }
  have cal : P'.cQ = 22 * Real.log (Q : ℚ) := rfl
  let X' := periodComputedShapeModel P' cal hz pres size realField U x enc v₀
  have ok : X'.DescOk ⟨(g,j),init,children,target⟩ :=
    ⟨valid.pos,valid.lt,valid.four_le,valid.le,valid.maj,valid.pieces,valid.pow,valid.hyp⟩
  have pp : 0 < p := (Fact.out : p.Prime).pos
  have np : 0 < n := by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos
  have cols : 2*j ≤ P.D := valid.le
  let D := periodSchedulerSamplingRank n δ P.D
  have rank : writtenShapeRank ((2*j) • ω δ g)*n ≤ D := periodSchedulerSamplingRank_le (D := P.D) (by
    rw [cols_smul, cols_ω hg.1 hg.2.le, mul_one]
    exact cols.trans (by omega))
  have sub (a : Pset δ g j) : writtenShapeRank (nuOf g (2*j) a.1)*n ≤ D :=
    periodSchedulerSamplingRank_le (D := P.D) ((cols_nuOf_le hg.1 hg.2 (mem_Pset.1 a.2).1).trans (by omega))
  have budget := periodSchedulerCallTheta_budget (g := g) h pp np valid.four_le valid.le
  have spec := (periodSchedulerImprovementRaw_spec P' cal hz pres size realField U x enc v₀ hg init children target
    budget lo hi (periodSchedulerCallTheta_pow h) laws failure plane accurate rank sub answers ok).1.sure
  exact (spec (some (.inr Y)) out (.inr Y) rfl).1

end PrimeFiltration.OneField
