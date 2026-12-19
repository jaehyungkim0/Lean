import PrimeFiltration.PeriodTowerProperCore
import PrimeFiltration.PeriodTowerForwardCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot QL.RankTwo
open scoped ENNReal

/-- A proper step runs the child scheduler, forwards its plane calls to
the precisely preceding stage, and returns the written parent reply. -/
noncomputable def periodTowerProperBody {k : ℕ} (q : PeriodTowerQuery (k+1)) :
    Alg (SamplingAndCoins ⊞ periodTowerSig k) (WrittenPlaneReply q.1.1) :=
  ((periodTowerProperCore q).subst
    (periodTowerForward q.1.conductor (periodTowerProperCoreTheta q) k)).bind
      fun r => Alg.pure (r.getD (.inr 0))

set_option maxRecDepth 1600 in
set_option maxHeartbeats 2500000 in
theorem periodTowerProperBody_sure {k : ℕ} (cs power : ℕ) (q : PeriodTowerQuery (k+1))
    (size : ∀ w : PeriodTowerPlaneData, ∀ h : w.Valid, ∀ a : WrittenPlaneReply w.1,
      periodTowerDataCorrect w h a → writtenPlaneAnswers w.1 power w.query a) :
    (periodTowerProperBody q).Sure ((QL.gaussian cs).add (periodTowerCorrect k)).ans
      (periodTowerCorrect (k+1) q) := by
  let c := periodTowerChildFieldData q.1
  let h := periodTowerChildFieldData_valid q.2.1 (periodTowerProper_degree q)
  let ans := (baseAns cs).add (writtenPlaneAnswers c.1 power)
  have run := periodTowerProperCore_abides q ans
  have sure := run.sure.subst_asked
    (h := periodTowerForward q.1.conductor (periodTowerProperCoreTheta q) k) fun r o =>
      periodTowerForward_sure h.prime h.odd h.degree_pos h.degree_dvd
        (periodSchedulerCallTheta_pow (periodTowerProperCoreOk q)) (periodTowerProperCoreQuality_le q)
        (periodTowerChildFieldData_depth q) size r (run.asks r o)
  unfold periodTowerProperBody
  refine sure.bind fun r hr => Alg.Sure.pure ?_
  obtain ⟨a,rfl,valid⟩ := hr
  exact valid

set_option maxRecDepth 1600 in
set_option maxHeartbeats 2400000 in
theorem periodTowerProperBody_events {k : ℕ} (cs : ℕ) (q : PeriodTowerQuery (k+1)) :
    (periodTowerProperBody q).events ((QL.gaussian cs).add (periodTowerCorrect k)).laws ≤
      (periodTowerProperCore q).events (gauss.add (periodTowerProperCoreLaw q)) := by
  let c := periodTowerChildFieldData q.1
  let h := periodTowerChildFieldData_valid q.2.1 (periodTowerProper_degree q)
  have run := periodTowerProperCore_abides q ⊤
  have e := periodTowerForward_events (L := gauss.add (periodTowerProperCoreLaw q))
    (L' := ((QL.gaussian cs).add (periodTowerCorrect k)).laws) h.prime h.odd h.degree_pos h.degree_dvd
    (periodSchedulerCallTheta_pow (periodTowerProperCoreOk q)) (periodTowerProperCoreQuality_le q)
    (periodTowerChildFieldData_depth q) ((gauss.add (periodTowerProperCoreLaw q)).good_top 1)
    run.asks (gaussBits_subset cs) fun r v =>
      periodTowerPlaneAllowed_forward c h (periodSchedulerCallTheta_pow (periodTowerProperCoreOk q))
        (periodTowerChildFieldData_depth q) r v
  exact e

/-- The numerical parameters of a forwarded call are fixed by the
parent, even when the shear depends on earlier oracle replies. -/
def PeriodTowerCalls (k p n Θ D : ℕ) : (SamplingAndCoins ⊞ periodTowerSig k).Query → Prop :=
  Sum.elim (OnInstance D) fun q => q.1.conductor = p ∧ q.1.1 = n ∧ q.1.scale = Θ

set_option maxRecDepth 1600 in
set_option maxHeartbeats 2500000 in
theorem periodTowerProperBody_asks {k : ℕ} (cs power : ℕ) (q : PeriodTowerQuery (k+1))
    (size : ∀ w : PeriodTowerPlaneData, ∀ h : w.Valid, ∀ a : WrittenPlaneReply w.1,
      periodTowerDataCorrect w h a → writtenPlaneAnswers w.1 power w.query a) :
    (periodTowerProperBody q).Asks ((QL.gaussian cs).add (periodTowerCorrect k)).ans
      (PeriodTowerCalls k q.1.conductor (periodTowerChildFieldData q.1).1
        (periodTowerProperCoreTheta q) (periodTowerProperCoreD q)) := by
  let c := periodTowerChildFieldData q.1
  let h := periodTowerChildFieldData_valid q.2.1 (periodTowerProper_degree q)
  let ans := (baseAns cs).add (writtenPlaneAnswers c.1 power)
  have run := periodTowerProperCore_abides q ans
  have pow := periodSchedulerCallTheta_pow (periodTowerProperCoreOk q)
  have depth := periodTowerChildFieldData_depth q
  have quality := periodTowerProperCoreQuality_le q
  have transported := Alg.Asks.subst_asked (t := periodTowerProperCore q) (ans := ans)
    (ans' := ((QL.gaussian cs).add (periodTowerCorrect k)).ans) (h := periodTowerForward q.1.conductor (periodTowerProperCoreTheta q) k)
    (ok' := PeriodTowerCalls k q.1.conductor c.1 (periodTowerProperCoreTheta q) (periodTowerProperCoreD q))
    (fun r o => periodTowerForward_sure h.prime h.odd h.degree_pos h.degree_dvd pow quality depth size r (run.asks r o))
    (fun r o => by
      have dom := run.asks r o
      cases r with
      | inl s =>
        rw [periodTowerForward_inl]
        exact Alg.Asks.ask dom
      | inr s =>
        have valid := periodTowerForwardData_valid h.prime h.odd h.degree_pos h.degree_dvd pow quality dom
        rw [periodTowerForward_inr (p := q.1.conductor) (Θ := periodTowerProperCoreTheta q) s ⟨valid,depth⟩]
        exact Alg.Asks.ask ⟨rfl,rfl,rfl⟩)
  exact transported.bind fun _ _ => Alg.Asks.pure

end PrimeFiltration.OneField
