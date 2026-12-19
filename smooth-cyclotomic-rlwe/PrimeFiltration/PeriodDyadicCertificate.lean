import PrimeFiltration.PeriodSchedulerCertificate
import PrimeFiltration.PeriodDyadicSchedulerCycles

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Module NumberField Matrix RankOne

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} {A : Fin (n+1) → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 2200000 in
/-- Every ending run of the initialized dyadic scheduler carries the
approximate certificate for the chain that it actually returned. -/
theorem periodDyadicSchedulerCycles_certified [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (periodCalibration p (n+1), δ, η))
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ periodSchedulerCallTheta p (n+1) δ η)
    (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery (periodSchedulerCallTheta p (n+1) δ η) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ (periodSchedulerCallTheta p (n+1) δ η)
        (periodSchedulerCallTheta_pow h) planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (answers : AllowedAnswers (WrittenImprovementSig (n+1))) :
    let P := periodSchedulerSetting h
    let callΘ := periodSchedulerCallTheta p (n+1) δ η
    let R := periodDyadicSchedulerKit θ U.lat p (periodCalibration p (n+1)) P.M
      (periodSchedulerTheta p (n+1) δ η)
      (periodMultiplicationTable p (fun i => (A i).image ZMod.val)) x
    (periodDyadicSchedulerCycles h U x hx A planeScale).Abides answers
      (WrittenImprovementCalls p callΘ (periodSchedulerSamplingRank (n+1) δ P.D))
      (fun r : R.Tab P.D × (List R.Sub × R.Tab P.D) =>
        Certificate U.lat (chainOf WrittenSaturated.read r.2.1) (3/16 * η) P.mc
          (fun g => (decodeWeylMajorant θ ⟨_, r.2.2.get (P.mc • ω δ g.1)⟩).2.φ)) := by
  intro P callΘ R
  have execution := periodDyadicSchedulerCycles_abides h hz pres size realField U x hx v₀
    lo hi laws failure plane accurate answers
  refine ⟨?_, execution.asks⟩
  intro r reached
  obtain ⟨inv, roots⟩ := execution.sure r reached
  apply periodSchedulerCertificate h hz pres size realField U x hx v₀ r.1 r.2.2 r.2.1
  · exact ⟨⟨inv.ones,inv.family,inv.bot,inv.top,inv.le,inv.slack⟩,inv.term,inv.increasing⟩
  · exact roots

end PrimeFiltration.OneField
