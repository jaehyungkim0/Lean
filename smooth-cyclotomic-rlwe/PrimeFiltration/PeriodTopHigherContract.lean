import PrimeFiltration.PeriodTopScheduler
import PrimeFiltration.PeriodTowerForwardCost
import PrimeFiltration.PeriodTowerProperBody
import PrimeFiltration.PeriodTowerPlaneLaw
import QL.P01.Oracle.VegasFamily

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot NumberField Module
open scoped ENNReal

namespace PeriodTopInstance

abbrev stage (x : PeriodTopInstance) : ℕ := periodTowerDepth (x.input.degreePred+1)

noncomputable def samplingDim (x : PeriodTopInstance) (rk : 2 ≤ x.input.rank) : ℕ :=
  periodSchedulerSamplingRank (x.input.degreePred+1) x.input.rank (periodSchedulerSetting (x.ok rk)).D

theorem quality_pos (x : PeriodTopInstance) : 1 ≤ x.quality := by
  have first : 1 ≤ x.input.conductor := x.prime.pos
  exact first.trans (periodTowerQuality_ge x.prime.pos)

theorem planeFailure (x : PeriodTopInstance) (rk : 2 ≤ x.input.rank) (t : Fin (x.input.degreePred+1) → ℚ)
    (μ : PMF (WrittenPlaneReply (x.input.degreePred+1)))
    (m : μ ∈ x.planeLaws rk (writtenImprovementPlaneQuery x.callTheta t)) :
    μ.prob {a | ¬ WrittenPlaneReply.Correct x.toPeriodTopFieldInput.basis x.callTheta
      (periodSchedulerCallTheta_pow (x.ok rk)) (x.quality : ℚ) t a} ≤ 0 :=
  periodTowerPlaneAllowed_failure x.compareData (x.compareData_valid rk) _ _ t μ m

set_option maxHeartbeats 3000000 in
theorem higher_abides (x : PeriodTopInstance) (rk : 2 ≤ x.input.rank)
    (ans : AllowedAnswers (WrittenImprovementSig (x.input.degreePred+1))) :
    (x.higher rk).Abides ans (WrittenImprovementCalls x.input.conductor x.callTheta (x.samplingDim rk))
      (IsFiltrationOver x.toPeriodTopFieldInput.basis x.input.lattice x.lattice) := by
  have eq := x.latData_eq
  have lo : (1:ℚ) ≤ (x.quality:ℚ) := by exact_mod_cast x.quality_pos
  have hi : (x.quality:ℚ) ≤ (x.callTheta:ℚ) := by exact_mod_cast x.quality_le rk
  have h := periodHigherRankOracleFiltration_abides (F := x.F) (K := CyclotomicField x.input.conductor ℚ)
    (x.ok rk) x.odd x.root (periodTopPresentation x.odd x.degree_dvd)
    (periodTopPresentation_size x.odd x.degree_dvd)
    (fun u => @periodTowerRealEmbeddings _ _ (periodTopField_totalReal x.odd x.degree_dvd) u)
    x.latData x.input.lattice x.latData_enc x.place lo hi (x.planeLaws rk) 0 (x.planeFailure rk) (by norm_num) ans
  exact ⟨h.sure.mono fun a ha => eq ▸ ha,h.asks⟩

noncomputable def openHigher (x : PeriodTopInstance) (rk : 2 ≤ x.input.rank) :
    Alg (SamplingAndCoins ⊞ periodTowerSig x.stage) (List (List (List ℤ))) :=
  (x.higher rk).subst (periodTowerForward x.input.conductor x.callTheta x.stage)

set_option maxHeartbeats 2100000 in
theorem openHigher_abides (x : PeriodTopInstance) (rk : 2 ≤ x.input.rank) (cs power : ℕ)
    (size : ∀ w : PeriodTowerPlaneData, ∀ h : w.Valid, ∀ a : WrittenPlaneReply w.1,
      periodTowerDataCorrect w h a → writtenPlaneAnswers w.1 power w.query a) :
    (x.openHigher rk).Abides ((QL.gaussian cs).add (periodTowerCorrect x.stage)).ans
      (PeriodTowerCalls x.stage x.input.conductor (x.input.degreePred+1) x.callTheta (x.samplingDim rk))
      (IsFiltrationOver x.toPeriodTopFieldInput.basis x.input.lattice x.lattice) := by
  let n := x.input.degreePred+1
  let p := x.input.conductor
  let ans := (baseAns cs).add (writtenPlaneAnswers n power)
  let ans' := ((QL.gaussian cs).add (periodTowerCorrect x.stage)).ans
  let run := x.higher_abides rk ans
  let pow := periodSchedulerCallTheta_pow (x.ok rk)
  let qual := x.quality_le rk
  let f := periodTowerForward (n := n) p x.callTheta x.stage
  have sound q (h : (x.higher rk).Asked ans q) : (f q).Sure ans' (ans q) :=
    periodTowerForward_sure x.prime x.odd (Nat.succ_pos _) x.degree_dvd pow qual rfl size q (run.asks q h)
  refine ⟨run.sure.subst_asked sound, Alg.Asks.subst_asked sound fun q h => ?_⟩
  have dom := run.asks q h
  cases q with
  | inl q =>
    rw [periodTowerForward_inl]
    exact Alg.Asks.ask dom
  | inr q =>
    have val := periodTowerForwardData_valid x.prime x.odd (Nat.succ_pos _) x.degree_dvd pow qual dom
    rw [periodTowerForward_inr (p := p) (Θ := x.callTheta) q ⟨val,rfl⟩]
    exact Alg.Asks.ask ⟨rfl,rfl,rfl⟩

theorem openHigher_events (x : PeriodTopInstance) (rk : 2 ≤ x.input.rank) (cs : ℕ) :
    (x.openHigher rk).events ((QL.gaussian cs).add (periodTowerCorrect x.stage)).laws ≤
      (x.higher rk).events (gauss.add (x.planeLaws rk)) :=
  periodTowerForward_events
    (L := gauss.add (x.planeLaws rk)) (L' := ((QL.gaussian cs).add (periodTowerCorrect x.stage)).laws)
    x.prime x.odd (Nat.succ_pos _) x.degree_dvd (periodSchedulerCallTheta_pow (x.ok rk)) (x.quality_le rk)
    rfl ((gauss.add (x.planeLaws rk)).good_top 1) (x.higher_abides rk ⊤).asks (gaussBits_subset cs)
    (fun q v => periodTowerPlaneAllowed_forward x.compareData (x.compareData_valid rk)
      (periodSchedulerCallTheta_pow (x.ok rk)) rfl q v)

end PeriodTopInstance

end PrimeFiltration.OneField
