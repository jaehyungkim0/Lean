import PrimeFiltration.PrimePowerImprovementTrial
import PrimeFiltration.PeriodImprovementTrialProb

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.RankTwo Matrix NumberField Module OneField
open scoped ENNReal

variable {n r u δ g j p a Θ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    {E : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal E] [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1400000 in
/-- An accepted draw and a correct plane reply suffice for progress.
The two oracle failure bounds add for the actual written trial. -/
theorem primePowerImprovementTrial_prob (hT : IsMultiplicationTable θ T)
    (traceData : PrimePowerRealTraceData p a θ)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (s a₀ : ℚ) (pol : IsPow2 (Θ : ℚ))
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (laws : Laws (writtenPlaneSig n))
    (Bad : WrittenImprovementSample n r → Prop) (Good : WrittenImprovementTrialResult n r → Prop)
    (bnd : ℝ≥0∞) (failure : ℝ)
    (draw : (primePowerImprovementDraw p (p^(a+1)) Θ T x e f s q G χ).prob gauss
      (fun o => ∀ S ∈ o, Bad S) ≤ bnd)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ pol a₀ t a} ≤ failure)
    (progress : ∀ S, ¬Bad S →
        (∀ H, WrittenPlaneReply.Correct θ Θ pol a₀ S.2.2 (.inl H) →
          Good (.inl (writtenImprovementMajorant T Θ a₀ s q G χ S H))) ∧
        (∀ z, WrittenPlaneReply.Correct θ Θ pol a₀ S.2.2 (.inr z) →
          Good (.inr (writtenImprovementCut T X S.1 χ z)))) :
    (primePowerImprovementTrial p (p^(a+1)) Θ T x e f a₀ s q G χ X).prob (gauss.add laws)
      (fun o => ∀ out ∈ o, ¬Good out) ≤ bnd + ENNReal.ofReal failure := by
  classical
  unfold primePowerImprovementTrial Alg.andThen
  apply Alg.prob_bind_le (P := fun o => ∀ S ∈ o, Bad S) ((Alg.prob_inl (L := gauss) (L' := laws)).trans_le draw)
  rintro (_ | S) _ hBad
  · exact (hBad (by simp)).elim
  · have safe : ¬Bad S := fun h => hBad (by simpa using h)
    change (Alg.ask (S := WrittenImprovementSig n) (.inr (writtenImprovementPlaneQuery Θ S.2.2))).prob
      (gauss.add laws) (fun answer => ∀ out ∈ primePowerWrittenImprovementReply T Θ a₀ s q G χ X S answer,
        ¬Good out) ≤ ENNReal.ofReal failure
    apply Alg.prob_ask_le
    intro μ law
    refine (PMF.pr_mono _ ?_).trans (plane S.2.2 μ law)
    intro answer outBad correct
    change ∀ out ∈ primePowerWrittenImprovementReply T Θ a₀ s q G χ X S answer, ¬Good out at outBad
    unfold primePowerWrittenImprovementReply at outBad
    obtain ⟨formGood,lineGood⟩ := progress S safe
    cases answer with
    | inl H =>
      have test := (primePowerPlaneFormAccept_iff hT traceData B hB a₀ Θ pol S.2.2 H).2 correct
      dsimp only [Sum.elim_inl] at outBad
      rw [ite_eq_left test] at outBad
      exact outBad _ (by simp) (formGood H correct)
    | inr z =>
      have test := (primePowerPlaneLineAccept_iff hT (primePowerUnitRow_eq hT traceData) B hB Θ pol S.2.2 z).2 correct
      dsimp only [Sum.elim_inr] at outBad
      rw [ite_eq_left test] at outBad
      exact outBad _ (by simp) (lineGood z correct)


end PrimeFiltration
