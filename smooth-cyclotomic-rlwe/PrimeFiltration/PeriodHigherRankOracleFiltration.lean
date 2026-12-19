import PrimeFiltration.PeriodModificationPacketRun
import PrimeFiltration.PeriodModificationMatrices
import QL.Text.Alg.Loops.Lists

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} {A : Fin (n+1) → Finset (ZMod p)} [IsTotallyReal F]

/-- Run the actual scheduler on every written residue modification. -/
noncomputable def periodModificationPacketsRun [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (h : ParOk (periodCalibration p (n+1), δ, periodExactTolerance (n+1)))
    (hp : 2 < p) (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (planeScale : ℚ) :
    Alg (WrittenImprovementSig (n+1)) (List (WrittenModificationPacket (n+1) δ)) :=
  Alg.mapA (periodModificationMatrices p δ) (fun M =>
    periodModificationPacketRun h hp hz pres size U x hx v₀ M planeScale)

/-- Run the actual scheduler on every written residue modification and
recover the exact filtration from the returned packets. -/
noncomputable def periodHigherRankOracleFiltration [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (h : ParOk (periodCalibration p (n+1), δ, periodExactTolerance (n+1)))
    (hp : 2 < p) (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (planeScale : ℚ) :
    Alg (WrittenImprovementSig (n+1)) (List (List (List ℤ))) :=
  let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
  (periodModificationPacketsRun h hp hz pres size U x hx v₀ planeScale).bind fun packets =>
      Alg.step [] (writtenPeriodFiltrationRaw T x (periodModificationPacketGroups p T x packets))

private theorem periodPacketList_matches {α β : Type} {R : α → β → Prop}
    {l : List α} {m : List β} (h : List.Forall₂ R l m) :
    ∀ x ∈ l, ∃ y ∈ m, R x y := by
  induction h with
  | nil => simp
  | cons ok _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_,List.mem_cons_self,ok⟩
    · obtain ⟨y,hy,hyx⟩ := ih x hx
      exact ⟨y,List.mem_cons_of_mem _ hy,hyx⟩

set_option maxHeartbeats 2600000 in
theorem periodModificationPacketsRun_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (h : ParOk (periodCalibration p (n+1), δ, periodExactTolerance (n+1)))
    (hp : 2 < p) (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) {planeScale : ℚ} (lo : 1 ≤ planeScale)
    (hi : planeScale ≤ periodSchedulerCallTheta p (n+1) δ (periodExactTolerance (n+1)))
    (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery
      (periodSchedulerCallTheta p (n+1) δ (periodExactTolerance (n+1))) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ (periodSchedulerCallTheta p (n+1) δ (periodExactTolerance (n+1)))
        (periodSchedulerCallTheta_pow h) planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (ans : AllowedAnswers (WrittenImprovementSig (n+1))) :
    let q := periodResiduePrime hp hz F
    let ε := (3/16 : ℝ) * periodExactTolerance (n+1)
    (periodModificationPacketsRun h hp hz pres size U x hx v₀ planeScale).Abides ans
      (WrittenImprovementCalls p (periodSchedulerCallTheta p (n+1) δ (periodExactTolerance (n+1)))
        (periodSchedulerSamplingRank (n+1) δ (periodSchedulerSetting h).D))
      (fun packets =>
        (∀ packet ∈ packets, ∃ S, ModificationPacketFor θ U.lat q S packet ε) ∧
        (∀ S, ∃ packet ∈ packets, ModificationPacketFor θ U.lat q S packet ε)) := by
  intro q ε
  let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let basis (i : Fin δ) := read (writtenPeriodResidueBasis p (fun a => (A a).card) T x i)
  let Q (M : Matrix (Fin δ) (Fin δ) (ZMod p)) := periodRowSubspace q U.lat.carrierModule basis M
  let run M := periodModificationPacketRun h hp hz pres size U x hx v₀ M planeScale
  have each M := periodModificationPacketRun_abides h hp hz pres size realField U x hx v₀ M
    lo hi laws failure plane accurate ans
  have program : (Alg.mapA (periodModificationMatrices p δ) run).Abides ans _ fun packets =>
      List.Forall₂ (fun M packet => ModificationPacketFor θ U.lat q (Q M) packet ε)
        (periodModificationMatrices p δ) packets :=
    ⟨Alg.Sure.mapA fun M _ => (each M).sure, Alg.Asks.mapA fun M _ => (each M).asks⟩
  refine ⟨?_,program.asks⟩
  intro packets out
  have paired := program.sure packets out
  have residue := writtenPeriodResidueBasis_spec hp hz pres size x U hx
  let e := ((periodResidueMap hp hz F).quotientKerEquivOfSurjective (periodResidueMap_surjective hp hz F)).symm
  have all : Function.Surjective Q := periodRowSubspace_surjective e residue
  have valid packet (mem : packet ∈ packets) : ∃ S, ModificationPacketFor θ U.lat q S packet ε := by
    have flip := List.Forall₂.flip paired
    obtain ⟨M,_,ok⟩ := periodPacketList_matches flip packet mem
    exact ⟨Q M,ok⟩
  have cover S : ∃ packet ∈ packets, ModificationPacketFor θ U.lat q S packet ε := by
    obtain ⟨M,rfl⟩ := all S
    exact periodPacketList_matches paired M (periodModificationMatrices_mem M)
  exact ⟨valid,cover⟩


set_option maxHeartbeats 2600000 in
theorem periodHigherRankOracleFiltration_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (h : ParOk (periodCalibration p (n+1), δ, periodExactTolerance (n+1)))
    (hp : 2 < p) (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) {planeScale : ℚ} (lo : 1 ≤ planeScale)
    (hi : planeScale ≤ periodSchedulerCallTheta p (n+1) δ (periodExactTolerance (n+1)))
    (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery
      (periodSchedulerCallTheta p (n+1) δ (periodExactTolerance (n+1))) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ (periodSchedulerCallTheta p (n+1) δ (periodExactTolerance (n+1)))
        (periodSchedulerCallTheta_pow h) planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (ans : AllowedAnswers (WrittenImprovementSig (n+1))) :
    (periodHigherRankOracleFiltration h hp hz pres size U x hx v₀ planeScale).Abides ans
      (WrittenImprovementCalls p (periodSchedulerCallTheta p (n+1) δ (periodExactTolerance (n+1)))
        (periodSchedulerSamplingRank (n+1) δ (periodSchedulerSetting h).D))
      (IsFiltrationOver θ x U.lat) := by
  have batch := periodModificationPacketsRun_abides h hp hz pres size realField U x hx v₀ lo hi laws failure
    plane accurate ans
  unfold periodHigherRankOracleFiltration
  exact batch.bind fun packets checked =>
    Alg.Abides.step (periodModificationPackets_spec hp hz pres size U.lat x hx packets checked.1 checked.2).2

end PrimeFiltration.OneField
