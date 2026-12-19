import PrimeFiltration.SmoothTotientSchedulerCertificate
import PrimeFiltration.SmoothTotientTidyImprovement

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Module NumberField Matrix OneField

variable {p cap n δ : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} [IsTotallyReal F]
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

/-- The descent service used by the initialized written scheduler. -/
noncomputable def smoothSchedulerDesc
    {η : ℚ} (h : ParOk (primePowerCalibration cap p (n+1), δ, η))
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ)
    {e : ℕ} (D₀ : Matrix (Fin e) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (planeScale : ℚ)
    (q : (smoothSchedulerKit θ U.lat ((n+1)*p) (primePowerCalibration cap p (n+1))
      (setting h).M (thetaOf (primePowerCalibration cap p (n+1)) δ (setting h).D) T one x).descSig.Query) :
    Alg (WrittenImprovementSig (n+1))
      ((smoothSchedulerKit θ U.lat ((n+1)*p) (primePowerCalibration cap p (n+1))
      (setting h).M (thetaOf (primePowerCalibration cap p (n+1)) δ (setting h).D) T one x).descSig.Answer q) :=
  let g := q.1.1
  let j := q.1.2
  let init := q.2.1
  let children := q.2.2.1
  let target := q.2.2.2
  if hg : g ∈ Set.Ioo 0 δ then
      Alg.retry ((smoothSchedulerImprovementRaw (j := j) hg p (primePowerCallTheta cap p (n+1) δ η) D₀ T one x planeScale target init children).bind
        fun o => Alg.step [] (o.bind (smoothTidyImprovementReply θ U.lat ((n+1)*p) T one x ((2*j) • ω δ g))))
  else pure (.inl init)

/-- Run the written scheduler with the Gaussian and lower-field
plane oracles. -/
noncomputable def smoothSchedulerRun
    {η : ℚ} (h : ParOk (primePowerCalibration cap p (n+1), δ, η))
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat)
    {e : ℕ} (D₀ : Matrix (Fin e) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (planeScale : ℚ) :=
  smoothSchedulerCycles h U x hx T one (smoothSchedulerDesc h U x D₀ T one planeScale)

set_option maxHeartbeats 4800000 in
theorem smoothSchedulerRun_abides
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
    (accurate : failure ≤ 1/32) (answers : AllowedAnswers (WrittenImprovementSig (n+1))) :
    let P := setting h
    let callΘ := primePowerCallTheta cap p (n+1) δ η
    let row (v : Place F) : ∑ j, |v (θ j)| ≤ (((n+1)*p : ℕ) : ℝ) :=
      (Finset.sum_le_sum (fun j _ => short v j)).trans_eq (by simp [Nat.cast_mul])
    let X := smoothSchedulerComparisonModel (p := p) P rfl row B hB hT one hOne U x hx v₀
    (smoothSchedulerRun h U x hx D₀ T one planeScale).Abides answers
      (WrittenImprovementCalls ((n+1)*p) callΘ (periodSchedulerSamplingRank (n+1) δ P.D))
      (fun r => X.Inv r.1 r.2.2 r.2.1 (η / (4*tau δ)) ∧ X.Roots r.2.2) := by
  intro P callΘ row X
  classical
  unfold smoothSchedulerRun
  apply smoothSchedulerCycles_abides h hz B hB short degree hT one hOne U x hx v₀ answers
  rintro ⟨⟨g,j⟩,init,children,target⟩ ok
  have hg : g ∈ Set.Ioo 0 δ := ⟨ok.pos, ok.lt⟩
  unfold smoothSchedulerDesc
  rw [dite_eq_left hg]
  let N := primePowerCalibration cap p (n+1)
  let Θ := thetaOf N δ P.D
  let Y := tableComputedShapeModel P rfl (m₁ := (n+1)*p) row B hB hT one hOne U x hx v₀
  have input : Y.DescOk ⟨(g,j),init,children,target⟩ :=
    ⟨ok.pos,ok.lt,ok.four_le,ok.le,ok.maj,ok.pieces,ok.pow,ok.hyp⟩
  have dyadic := primePowerCallTheta_pow h
  have callPos : 1 ≤ callΘ := Nat.succ_le_iff.2 (by exact_mod_cast dyadic.pos)
  obtain ⟨budget,count⟩ := smoothCallTheta_budget (NeZero.pos p) (Nat.succ_pos n) degree h ok.four_le ok.le
  have cert := smoothTidyImprovement_abides (D := periodSchedulerSamplingRank (n+1) δ P.D)
    P rfl (primePowerCallTheta_twice h).le callPos hz row B hB D₀ cols
    (fun v j => by rw [hB]; exact short v j) hT one hOne U x hx v₀
    hg init children target budget count lo hi dyadic laws failure plane accurate
    (periodSchedulerSamplingRank_le (D := P.D) (by
      rw [cols_smul, cols_ω ok.pos ok.lt.le, mul_one]
      have z := ok.le
      change 2*j ≤ P.D at z
      omega))
    (fun a => periodSchedulerSamplingRank_le (D := P.D) ((cols_nuOf_le ok.pos ok.lt (mem_Pset.1 a.2).1).trans (by
      have z := ok.le
      change 2*j ≤ P.D at z
      omega))) answers input
  refine ⟨?_, cert.1.asks.retry⟩
  intro a out
  have result := cert.1.sure _ (Alg.out_retry.1 out) a rfl
  exact ⟨fun _ => result.1 input, result.2⟩

end PrimeFiltration
