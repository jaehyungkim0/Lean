import PrimeFiltration.PeriodSchedulerCallTheta
import PrimeFiltration.SmoothTotientSchedulerImprovement
import PrimeFiltration.PrimePowerSchedulerBudget

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField OneField

variable {p cap n δ : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} [IsTotallyReal F]

set_option maxHeartbeats 3200000 in
/-- A group in a successful raw reply admits the saturation witness
used by the public scheduler. -/
theorem smoothSchedulerImprovementRaw_group [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (primePowerCalibration cap p (n+1), δ, η))
    (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ (v : Place F) j, |v (θ j)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (enc : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (init : WrittenNormalizedMajorant (n+1) (writtenShapeRank ((2*j) • ω δ g)))
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant (n+1) (writtenShapeRank (nuOf g (2*j) a.1)))
    (target : ℚ) {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ primePowerCallTheta cap p (n+1) δ η)
    (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery (primePowerCallTheta cap p (n+1) δ η) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ (primePowerCallTheta cap p (n+1) δ η)
        (primePowerCallTheta_pow h) planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (answers : AllowedAnswers (WrittenImprovementSig (n+1))) :
    let P := setting h
    let row (v : Place F) : ∑ j, |v (θ j)| ≤ (((n+1)*p : ℕ) : ℝ) :=
      (Finset.sum_le_sum (fun j _ => short v j)).trans_eq (by simp [Nat.cast_mul])
    let X := tableComputedShapeModel P (m₁ := (n+1)*p) rfl row B hB hT one hOne U x enc v₀
    let Q := primePowerCallTheta cap p (n+1) δ η
    X.DescOk ⟨(g,j),init,children,target⟩ →
    ∀ Y, (smoothSchedulerImprovementRaw hg p Q D₀ T one x planeScale target init children).Out
      answers (some (.inr Y)) →
      ∃ W : U.lat.Saturated, Y.map (periodReadTableau θ (Equiv.refl _)) = W.1.restrictScalars ℤ := by
  intro P row X Q valid Y out
  let Θ := thetaOf (primePowerCalibration cap p (n+1)) δ P.D
  let c := 22 * Real.log (Q : ℚ)
  have q1 : (1 : ℝ) ≤ Q := by exact_mod_cast (Nat.succ_le_iff.2 (by exact_mod_cast (primePowerCallTheta_pow h).pos) : 1 ≤ Q)
  have c0 : 0 ≤ c := by
    unfold c
    push_cast
    exact mul_nonneg (by norm_num) (Real.log_nonneg q1)
  have le : c ≤ P.cQ := by
    change c ≤ 22 * Real.log (Θ : ℚ)
    unfold c
    push_cast
    have eq : (2 : ℝ)*Q = Θ := by exact_mod_cast primePowerCallTheta_twice h
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by norm_num)
  let P' : Setting Const.boot (primePowerCalibration cap p (n+1)) δ η :=
    { P with cQ := c, cQ_nonneg := c0, cQ_le := le.trans P.cQ_le }
  have cal : P'.cQ = 22 * Real.log (Q : ℚ) := rfl
  let X' := tableComputedShapeModel P' (m₁ := (n+1)*p) cal row B hB hT one hOne U x enc v₀
  have ok : X'.DescOk ⟨(g,j),init,children,target⟩ :=
    ⟨valid.pos,valid.lt,valid.four_le,valid.le,valid.maj,valid.pieces,valid.pow,valid.hyp⟩
  have colsBudget : 2*j ≤ P.D := valid.le
  let D := periodSchedulerSamplingRank (n+1) δ P.D
  have rank : writtenShapeRank ((2*j) • ω δ g)*(n+1) ≤ D := periodSchedulerSamplingRank_le (D := P.D) (by
    rw [cols_smul, cols_ω hg.1 hg.2.le, mul_one]
    exact colsBudget.trans (by omega))
  have sub (a : Pset δ g j) : writtenShapeRank (nuOf g (2*j) a.1)*(n+1) ≤ D :=
    periodSchedulerSamplingRank_le (D := P.D) ((cols_nuOf_le hg.1 hg.2 (mem_Pset.1 a.2).1).trans (by omega))
  obtain ⟨budget,count⟩ := smoothCallTheta_budget (g := g) (NeZero.pos p) (Nat.succ_pos n) degree h valid.four_le valid.le
  have spec := (smoothSchedulerImprovementRaw_spec P' cal hz row B hB D₀ cols
    (fun v j => by rw [hB]; exact short v j) hT one hOne U x enc v₀ hg init children target
    budget count lo hi (primePowerCallTheta_pow h) laws failure plane accurate rank sub answers ok).1.sure
  exact (spec (some (.inr Y)) out (.inr Y) rfl).1

end PrimeFiltration
