import PrimeFiltration.PeriodModificationPackets
import PrimeFiltration.PeriodDyadicCertificate
import PrimeFiltration.PeriodModificationRecode

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} {A : Fin (n+1) → Finset (ZMod p)} [IsTotallyReal F]

/-- Run the initialized scheduler on the actual canonical modification and
return its written frame and chain. -/
noncomputable def periodModificationPacketRun [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (periodCalibration p (n+1), δ, η))
    (hp : 2 < p) (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (M : Matrix (Fin δ) (Fin δ) (ZMod p)) (planeScale : ℚ) :
    Alg (WrittenImprovementSig (n+1)) (WrittenModificationPacket (n+1) δ) :=
  let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
  let R := periodModificationRecode T x.2 (writtenPeriodModification (fun a => (A a).card) T x M)
  let spec := periodModificationRecode_spec hp hz pres size U x hx M v₀
  let U' := spec.choose_spec.choose
  let enc := spec.choose_spec.choose_spec.2
  (periodDyadicSchedulerCycles h U' R.2 enc A planeScale).bind fun r =>
    Alg.step [] (R.1, r.2.1.map Subtype.val)

set_option maxHeartbeats 2500000 in
theorem periodModificationPacketRun_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (periodCalibration p (n+1), δ, η))
    (hp : 2 < p) (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (M : Matrix (Fin δ) (Fin δ) (ZMod p))
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ periodSchedulerCallTheta p (n+1) δ η)
    (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery (periodSchedulerCallTheta p (n+1) δ η) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ (periodSchedulerCallTheta p (n+1) δ η)
        (periodSchedulerCallTheta_pow h) planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (ans : AllowedAnswers (WrittenImprovementSig (n+1))) :
    let q := periodResiduePrime hp hz F
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let read := periodReadTableau θ (Equiv.refl (Fin δ))
    let basis := writtenPeriodResidueBasis p (fun a => (A a).card) T x
    let S := periodRowSubspace q U.lat.carrierModule (fun i => read (basis i)) M
    let P := periodSchedulerSetting h
    (periodModificationPacketRun h hp hz pres size U x hx v₀ M planeScale).Abides ans
      (WrittenImprovementCalls p (periodSchedulerCallTheta p (n+1) δ η)
        (periodSchedulerSamplingRank (n+1) δ P.D))
      (fun packet => ModificationPacketFor θ U.lat q S packet (3/16 * η)) := by
  intro q T read basis S P
  let R := periodModificationRecode T x.2 (writtenPeriodModification (fun a => (A a).card) T x M)
  let spec := periodModificationRecode_spec hp hz pres size U x hx M v₀
  let hB := spec.choose
  let V := spec.choose_spec.choose
  let enc := spec.choose_spec.choose_spec.2
  have dataEq : V.lat = (U.lat.modif q S).pull (R.1.map θ.equivFun.symm) hB :=
    spec.choose_spec.choose_spec.1
  have certified := periodDyadicSchedulerCycles_certified h hz pres size realField V R.2 enc v₀
    lo hi laws failure plane accurate ans
  unfold periodModificationPacketRun
  refine certified.bind fun r result => ?_
  apply Alg.Abides.step
  refine ⟨hB,?_⟩
  let groups := r.2.1.map Subtype.val
  let Q (L : HermitianLattice F (Fin δ)) : Prop :=
    ∃ W : List (WrittenSaturated θ L), W.map Subtype.val = groups ∧
      let C := chainOf WrittenSaturated.read W
      ⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ, L.polygon g ≤ L.polygonOf C g + 3/16 * η
  have checked : Q V.lat := ⟨r.2.1,rfl,result.bot,result.top,fun g hg => (result.sound hg).2⟩
  exact Eq.mp (congrArg Q dataEq) checked

end PrimeFiltration.OneField
