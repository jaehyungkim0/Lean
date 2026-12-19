import SubexponentialFiltration.PackedInstance
import SubexponentialFiltration.PackedEventMultiplier
import SubexponentialFiltration.FullSchedulerEvents

namespace SubexponentialFiltration

open QL QL.P01 QL.Approx QL.Boot PrimeFiltration OneField NumberField Matrix Module
open SmoothTotientInstance
open scoped ENNReal

set_option maxHeartbeats 5300000 in
/-- The full filtration text has subexponentially many expected events
up to a polynomial in the written parameters. The bound includes the
value calls, chart lifting, retries, and Hermitian reduction. -/
theorem packedInstanceRun_events {Γ : Ctx} {x : Γ.ι → SmoothTotientInstance} (cs : ℕ)
    (data : Poly Γ fun i => (x i).input)
    (budget : PBd Γ fun i => smoothFiltrationRoom (fullInstanceParameters (x i))) :
    ∃ P, PBd Γ P ∧ ∀ i,
      let N := (x i).origin.conductor.totient
      let events := scheduledPlaneEvents N (x i).degree (x i).origin.conductor (chooseBlock N)
      (packedInstanceRun (x i)).events (gaussBits cs) ≤ (P i * (2*(events+1)) : ℕ) := by
  obtain ⟨feas,_,E,hE,outer⟩ := fullInstanceForward_resources cs data budget
  obtain ⟨bound,hbound,seen⟩ := feas.asks
  let L := gaussBits cs
  let seenPlane (i : Γ.ι) (q : FullPlaneQuery (x i)) :=
    (fullInstanceForward (x i)).Asked ((baseAns cs).add (fullPlaneService (x i))) (.inr q)
  have small : Small Γ (fun i => FullPlaneQuery (x i)) seenPlane := by
    refine .of_le hbound fun i q h => ?_
    have s := seen i (.inr q) h
    change (enc q.1).size ≤ bound i
    exact (Nat.le_add_left _ _).trans s
  let Δ := Γ.ext (fun i => FullPlaneQuery (x i)) seenPlane
  let v (i : Δ.ι) := x i.1
  let q (i : Δ.ι) := i.2.1
  let o (i : Δ.ι) := (v i).origin
  have cdata : Poly Δ fun i => (v i).input := data.weaken
  obtain ⟨hp,hg,_,_,_⟩ := setup_poly cdata
  have origin : Poly Δ o := (hp.mk hg).of_enc (fun _ => rfl)
  have hq : Poly Δ fun i => (q i).1 := Poly.var
  let w (i : Δ.ι) := writtenImprovementPlaneQuery (q i).1.1 (q i).1.2
  have written : Poly Δ w := writtenImprovementPlaneQuery_poly hq.fst hq.snd
  have valid (i : Δ.ι) : ValidShear (w i) := by
    let r := writtenImprovementPlaneRead ((o i).rationalBasis (weakTowerStage (o i)))
      (q i).1.1 (q i).2.1 (q i).1.2
    exact ⟨r.r_pow,r.x_pow,r.one_le_x⟩
  obtain ⟨J,hJ,boundTrial⟩ := packedPlaneEventMultiplier origin written valid
  let R i := 2*(scheduledPlaneEvents (x i).origin.conductor.totient (x i).degree (x i).origin.conductor
    (chooseBlock (x i).origin.conductor.totient)+1)
  have Rdom i : weakTowerEventBound (x i).origin (weakInstanceDepth (x i).origin) + 1 ≤ R i := by
    have h := packedPlane_eventBound_le (x i).origin
    change _ ≤ 2 * (scheduledPlaneEvents (x i).origin.conductor.totient (weakTowerDegree (x i).origin)
      (x i).origin.conductor (weakInstanceBlock (x i).origin) + 1)
    omega
  have bounded := hJ.of_ext small
  obtain ⟨Q,hQ,jq⟩ := bounded
  have attempt i (q : FullPlaneQuery (x i)) (h : seenPlane i q) :
      ((packedInstanceService (x i) q).events L ≤ 2*(1+(Q i*R i : ℕ))) ∧
        (packedInstanceService (x i) q).Sure L.ans (fullPlaneService (x i) q) := by
    let j : Δ.ι := ⟨i,q,h⟩
    have cert := packedPlaneAttempt_correct (v j).origin (Classical.choice inferInstance) q.2.1 q.1.2
    have fail := (Alg.wp_mono_laws (t := packedPlaneAttempt (v j).origin
      (writtenImprovementPlaneQuery q.1.1 q.1.2)) (gaussBits_subset cs) le_rfl le_rfl).trans cert.2
    have cost := (boundTrial j).trans (Nat.cast_le.mpr (Nat.mul_le_mul (jq i q h) (Rdom i)))
    exact ⟨planeRetry_events (L := L) cost fail,
      Alg.Sure.retry fun a trace => Alg.Sure.of_top cert.1 _ trace a rfl⟩
  refine ⟨fun i => (2*(Q i+1)+1)*E i,
    (((PBd.const 2).mul (hQ.add (.const 1))).add (.const 1)).mul hE,?_⟩
  intro i
  let price : ℝ≥0∞ := 2*(1+(Q i*R i : ℕ))+1
  have e : 1 ≤ price := le_add_self
  have law : ((QL.gaussian cs).add (fullPlaneService (x i))).laws =
      L.add (.on (fullPlaneService (x i))) := rfl
  have asked : ∀ q, (fullInstanceForward (x i)).Asked (L.ans.add (fullPlaneService (x i))) (.inr q) →
      seenPlane i q := fun q trace => trace.mono (fun r a h => by
        cases r with
        | inl r => exact gaussBits_ans cs r a h
        | inr r => exact h)
  have bound := events_answer_mixed (t := fullInstanceForward (x i))
    (serve := packedInstanceService (x i)) (L := L) (allowed := fullPlaneService (x i)) (c := price) e
    (fun q h => (attempt i q (asked q h)).2) (fun q h => by
      have eq : price - 1 = 2*(1+(Q i*R i : ℕ)) :=
        ENNReal.add_sub_cancel_right ENNReal.one_ne_top
      rw [eq]
      exact (attempt i q (asked q h)).1)
  have close : (packedInstanceRun (x i)).events L ≤ price * (E i : ℝ≥0∞) := by
    unfold packedInstanceRun instanceFiltrationWith smoothRealExact packedInstanceReal smoothFiltrationRun
    apply events_bind_step_laws
    apply events_bind_step_laws
    exact bound.trans (mul_le_mul' le_rfl (law ▸ outer i))
  refine close.trans ?_
  change price * ↑(E i) ≤ ((2*(Q i+1)+1)*E i*R i : ℕ)
  have pBound : price ≤ ((2*(Q i+1)+1)*R i : ℕ) := by
    push_cast
    have r : (1 : ℝ≥0∞) ≤ R i := by
      simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ≥0∞)).mpr
        (show 1 ≤ R i from Nat.succ_le_succ (Nat.zero_le _))
    calc
      _ ≤ 2*((R i : ℝ≥0∞)+Q i*R i)+R i := by
        dsimp only [price]
        push_cast
        exact add_le_add (mul_le_mul' le_rfl (add_le_add_left r _)) r
      _ = _ := by ring
  exact (mul_le_mul' pBound le_rfl).trans_eq (by push_cast; ring)


theorem packedInstanceRun_onInstance {Γ : Ctx} {x : Γ.ι → SmoothTotientInstance} (cs : ℕ)
    (data : Poly Γ (fun i => (x i).input))
    (budget : PBd Γ (fun i => smoothFiltrationRoom (fullInstanceParameters (x i)))) :
    ∀ i, (packedInstanceRun (x i)).Asks (baseAns cs)
      (OnInstance (max (packedSamplingDimension (x i).origin)
        (periodSchedulerSamplingRank (x i).degree ((x i).rank+(x i).rank)
          (setting (fullInstanceParameters (x i))).D))) := by
  obtain ⟨_,ask,_,_,_⟩ := fullInstanceForward_resources cs data budget
  intro i
  unfold packedInstanceRun instanceFiltrationWith smoothRealExact packedInstanceReal smoothFiltrationRun
  refine Alg.Asks.bind (Alg.Asks.bind ?_ (fun _ _ => .step)) (fun _ _ => .step)
  refine Alg.Asks.answer_asked (t := fullInstanceForward (x i))
    (fun q _ => packedInstanceService_sure (x i) q (baseAns cs))
    (fun r o => OnInstance.mono (le_max_right ..) r (ask i (.inl r) o)) ?_
  intro q _
  let w := writtenImprovementPlaneQuery q.1.1 q.1.2
  let r := writtenImprovementPlaneRead ((x i).origin.rationalBasis (x i).stage) q.1.1 q.2.1 q.1.2
  have valid : ValidShear w := ⟨r.r_pow,r.x_pow,r.one_le_x⟩
  exact (packedPlaneReply_onInstance (x i).origin cs w valid).mono (OnInstance.mono (le_max_left ..))

end SubexponentialFiltration
