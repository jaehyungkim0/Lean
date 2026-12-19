import PrimeFiltration.SmoothTotientSchedulerRun
import PrimeFiltration.SmoothTotientExactAssembly

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Module NumberField OneField

variable {p cap n δ : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F}
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ} [IsTotallyReal F]

/-- Run the scheduler in the supplied coordinates and erase the saturation proofs. -/
noncomputable def smoothSchedulerApproximation [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (h : ParOk (primePowerCalibration cap p (n+1), δ, periodExactTolerance (n+1)))
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    {e : ℕ} (D₀ : Matrix (Fin e) (Fin (n+1)) ℚ) (one : Fin (n+1) → ℚ) (planeScale : ℚ)
    (v : WrittenLattice (n+1) δ) :
    Alg (WrittenImprovementSig (n+1)) (List (Submodule ℤ (Fin δ → Fin (n+1) → ℚ))) := by
  classical
  exact if valid : ∃ V : LatData F (Fin δ), IsEncodingOf θ v V.lat then
    (smoothSchedulerRun h valid.choose v valid.choose_spec D₀ T one planeScale).bind fun r =>
      Alg.step [] (r.2.1.map Subtype.val)
  else pure []

set_option maxHeartbeats 3300000 in
theorem smoothSchedulerApproximation_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (h : ParOk (primePowerCalibration cap p (n+1), δ, periodExactTolerance (n+1)))
    (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ (v : Place F) j, |v (θ j)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (v₀ : Place F)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ primePowerCallTheta cap p (n+1) δ (periodExactTolerance (n+1)))
    (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery (primePowerCallTheta cap p (n+1) δ (periodExactTolerance (n+1))) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ (primePowerCallTheta cap p (n+1) δ (periodExactTolerance (n+1)))
        (primePowerCallTheta_pow h) planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (answers : AllowedAnswers (WrittenImprovementSig (n+1))) :
    let P := setting h
    let callΘ := primePowerCallTheta cap p (n+1) δ (periodExactTolerance (n+1))
    ∀ (V : LatData F (Fin δ)) (v : WrittenLattice (n+1) δ), IsEncodingOf θ v V.lat →
      (smoothSchedulerApproximation (θ := θ) h T D₀ one planeScale v).Abides answers
        (WrittenImprovementCalls ((n+1)*p) callΘ (periodSchedulerSamplingRank (n+1) δ P.D))
        (fun raw => ∃ W : List (WrittenSaturated θ V.lat), W.map Subtype.val = raw ∧
          let C := chainOf WrittenSaturated.read W
          ⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ,
            V.lat.polygon g ≤ V.lat.polygonOf C g + 3/16 * periodExactTolerance (n+1)) := by
  classical
  intro P callΘ V v enc
  have valid : ∃ V : LatData F (Fin δ), IsEncodingOf θ v V.lat := ⟨V, enc⟩
  have written := valid.choose_spec
  have dataEq : valid.choose.lat = V.lat :=
    HermitianLattice.ext (Submodule.ext fun y => (written.2.1 y).trans (enc.2.1 y).symm)
      (Metric.ext (funext fun w => (written.2.2 w).trans (enc.2.2 w).symm))
  unfold smoothSchedulerApproximation
  rw [dite_eq_left valid]
  have run := smoothSchedulerRun_abides h hz B hB short degree D₀ cols hT one hOne
    valid.choose v valid.choose_spec v₀ lo hi laws failure plane accurate answers
  have row (w : Place F) : ∑ j, |w (θ j)| ≤ (((n+1)*p : ℕ) : ℝ) :=
    (Finset.sum_le_sum (fun j _ => short w j)).trans_eq (by simp [Nat.cast_mul])
  refine run.bind fun r result => ?_
  have certified := smoothSchedulerCertificate h row B hB hT one hOne valid.choose v valid.choose_spec v₀
    r.1 r.2.2 r.2.1 result.1 result.2
  apply Alg.Abides.step
  let groups := r.2.1.map Subtype.val
  let Q (L : HermitianLattice F (Fin δ)) : Prop :=
    ∃ W : List (WrittenSaturated θ L), W.map Subtype.val = groups ∧
      let C := chainOf WrittenSaturated.read W
      ⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ,
        L.polygon g ≤ L.polygonOf C g + 3/16 * periodExactTolerance (n+1)
  have checked : Q valid.choose.lat :=
    ⟨r.2.1, rfl, certified.bot, certified.top, fun g hg => (certified.sound hg).2⟩
  exact Eq.mp (congrArg Q dataEq) checked

/-- Reconstruct the exact filtration from the computed split-prime
modifications, using the written scheduler for their approximate chains. -/
noncomputable def smoothHigherRankOracleFiltration [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (h : ParOk (primePowerCalibration cap p (n+1), δ, periodExactTolerance (n+1)))
    (θ : Basis (Fin (n+1)) ℚ F) (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    {e : ℕ} (C : Matrix (Fin e) (Fin (n+1)) ℤ) (planeScale : ℚ)
    (x : WrittenLattice (n+1) δ) : Alg (WrittenImprovementSig (n+1)) (List (List (List ℤ))) :=
  smoothWithApproximation p C T x
    (smoothSchedulerApproximation (θ := θ) h T (C.map (Int.cast : ℤ → ℚ)) (tableUnit T) planeScale)

set_option maxHeartbeats 3200000 in
theorem smoothHigherRankOracleFiltration_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (h : ParOk (primePowerCalibration cap p (n+1), δ, periodExactTolerance (n+1)))
    (hz : IsPrimitiveRoot ζ p) (B : Basis (Fin (n+1)) ℤ (𝓞 F))
    (C : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin (n+1)) ℤ)
    (cols : ∀ j, ∑ i, (C i j : K) * ζ^i.val = ((B j : F) : K))
    (short : ∀ (v : Place F) j, |v (B j : F)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    (hT : IsMultiplicationTable (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F) T)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ)
    (hx : IsEncodingOf (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F) x U.lat) (v₀ : Place F)
    {planeScale : ℚ} (lo : 1 ≤ planeScale)
    (hi : planeScale ≤ primePowerCallTheta cap p (n+1) δ (periodExactTolerance (n+1)))
    (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ) :
    let θ := B.localizationLocalization ℚ (nonZeroDivisors ℤ) F
    let Θ := primePowerCallTheta cap p (n+1) δ (periodExactTolerance (n+1))
    (∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ (primePowerCallTheta_pow h) planeScale t a} ≤ failure) →
    failure ≤ 1/32 → ∀ answers : AllowedAnswers (WrittenImprovementSig (n+1)),
    (smoothHigherRankOracleFiltration h θ T C planeScale x).Abides answers
      (WrittenImprovementCalls ((n+1)*p) Θ (periodSchedulerSamplingRank (n+1) δ (setting h).D))
      (IsFiltrationOver θ x U.lat) := by
  intro θ Θ plane accurate answers
  have hb : ∀ j, (B j : F) = θ j := fun j => (Basis.localizationLocalization_apply ..).symm
  have correction : ∀ j, (C.map (Int.cast : ℤ → ℚ)).col j =
      (hz.powerBasis ℚ).basis.equivFun ((B j : F) : K) := by
    intro j
    apply (hz.powerBasis ℚ).basis.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_apply, ← cols j]
    apply Finset.sum_congr rfl
    intro i _
    change ((C i j : ℤ) : ℚ) • (hz.powerBasis ℚ).basis i = _
    rw [PowerBasis.basis_eq_pow, IsPrimitiveRoot.powerBasis_gen ℚ hz, Algebra.smul_def]
    simp
  have unit : θ.equivFun.symm (tableUnit T) = 1 := by
    rw [tableUnit_correct hT, LinearEquiv.symm_apply_apply]
  apply smoothWithApproximation_abides hz F.val B C cols T hT U x hx answers
  exact smoothSchedulerApproximation_abides h hz B hb
    (fun v j => hb j ▸ short v j) degree (C.map (Int.cast : ℤ → ℚ)) correction hT (tableUnit T) unit v₀
    lo hi laws failure plane accurate answers

end PrimeFiltration
