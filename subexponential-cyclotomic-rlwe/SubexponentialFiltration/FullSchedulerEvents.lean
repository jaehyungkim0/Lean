import SubexponentialFiltration.FullSchedulerResources
import SubexponentialFiltration.FullEventMultiplier
import SubexponentialFiltration.ExpectedEvents
import SubexponentialFiltration.SchedulerRoom
import SubexponentialFiltration.EventExponent

namespace SubexponentialFiltration

open QL QL.P01 QL.Approx QL.Boot PrimeFiltration OneField Module NumberField Matrix
open SmoothTotientInstance
open scoped ENNReal

private theorem fullInstance_degree_le_totient (x : SmoothTotientInstance) :
    x.degree ≤ x.origin.conductor.totient := by
  change x.origin.index x.stage + 1 ≤ _
  rw [x.origin.index_succ,(x.origin.dimensions x.stage).1,← x.origin.ambientDimension,
    ← (x.origin.primitive.powerBasis ℚ).finrank]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (x.origin.field x.stage).val.toLinearMap) (x.origin.field x.stage).val.injective

private noncomputable def fullInstanceServing (i : SmoothTotientInstance) (q : FullPlaneQuery i) :=
  fullPlaneReply i.origin.conductor (chooseBlock i.origin.conductor.totient)
    (i.origin.integralCoordinates i.stage) (i.origin.multiplication i.stage)
    (tableUnit (i.origin.multiplication i.stage)) (writtenImprovementPlaneQuery q.1.1 q.1.2)

set_option maxHeartbeats 5300000 in
/-- The full filtration text has subexponentially many expected events
up to a polynomial in the written parameters. The bound includes the
value calls, chart lifting, retries, and Hermitian reduction. -/
theorem fullInstanceRun_events {Γ : Ctx} {x : Γ.ι → SmoothTotientInstance} (cs : ℕ)
    (data : Poly Γ fun i => (x i).input)
    (budget : PBd Γ fun i => smoothFiltrationRoom (fullInstanceParameters (x i))) :
    ∃ P, PBd Γ P ∧ ∀ i,
      let N := (x i).origin.conductor.totient
      let events := scheduledPlaneEvents N (x i).degree (x i).origin.conductor (chooseBlock N)
      (fullInstanceRun (x i)).events (gaussBits cs) ≤ (P i * (events+1) : ℕ) := by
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
  let m (i : Δ.ι) := (v i).origin.conductor
  let n (i : Δ.ι) := (v i).origin.index (v i).stage
  let N (i : Δ.ι) := (m i).totient
  let k (i : Δ.ι) := chooseBlock (N i)
  let C (i : Δ.ι) := (v i).origin.integralCoordinates (v i).stage
  let T (i : Δ.ι) := (v i).origin.multiplication (v i).stage
  let one (i : Δ.ι) := tableUnit (T i)
  let θ (i : Δ.ι) := (v i).origin.rationalBasis (v i).stage
  let B (i : Δ.ι) := (v i).origin.basis (v i).stage
  let : ∀ i : Δ.ι, NeZero (m i) := fun _ => inferInstance
  let : ∀ i : Δ.ι, Field (v i).origin.Ambient := fun _ => inferInstance
  let : ∀ i : Δ.ι, NumberField (v i).origin.Ambient := fun _ => inferInstance
  let : ∀ i : Δ.ι, IsCyclotomicExtension {m i} ℚ (v i).origin.Ambient := fun _ => inferInstance
  let : ∀ i : Δ.ι, IsTotallyReal ((v i).origin.field (v i).stage) := fun _ => inferInstance
  have cdata : Poly Δ fun i => (v i).input := data.weaken
  obtain ⟨hp,_,_,hn,_⟩ := setup_poly cdata
  obtain ⟨hDim,_,_,_,hD,hT⟩ := blockCoordinates_poly cdata
  have hC : Poly Δ C := hD.matrix_map (φ := fun _ => Rat.num) Poly.var.rat_num
  have hq : Poly Δ fun i => (q i).1 := Poly.var
  have oneEq (i : Δ.ι) : (θ i).equivFun.symm (one i) = 1 := by
    unfold one
    rw [tableUnit_correct ((v i).origin.basis_product (v i).stage),LinearEquiv.symm_apply_apply]
  have calcSpec := fullPlaneEventMultiplier (Γ := Δ) (n := n) (k := k)
    (fun i => (v i).origin.primitive) (fun i => (v i).origin.large) (fun i => fullInstance_degree_le_totient (v i))
    B (fun i j => (v i).origin.basis_value (v i).stage j)
    (fun i => (v i).origin.integralCoordinates_spec (v i).stage) (fun i => (v i).origin.basis_product (v i).stage)
    oneEq (fun i => (q i).2.1) hp hn hDim hC hT (tableUnit_poly hn hT) hq.fst hq.snd
  obtain ⟨J,hJ,boundTrial⟩ := calcSpec
  let R (i : Γ.ι) := scheduledPlaneEvents (x i).origin.conductor.totient (x i).degree (x i).origin.conductor
    (chooseBlock (x i).origin.conductor.totient)+1
  have bounded := hJ.of_ext small
  obtain ⟨Q,hQ,jq⟩ := bounded
  have attempt i (q : FullPlaneQuery (x i)) (h : seenPlane i q) :
      ((fullInstanceServing (x i) q).events L ≤ 2*(1+(Q i*R i : ℕ))) ∧
        (fullInstanceServing (x i) q).Sure L.ans (fullPlaneService (x i) q) := by
    let j : Δ.ι := ⟨i,q,h⟩
    have cert := fullPlaneAttempt_spec (k := k j) (v j).origin.large (fullInstance_degree_le_totient (v j))
      (v j).origin.primitive (B j) (fun z => (v j).origin.basis_value (v j).stage z) (C j)
      ((v j).origin.integralCoordinates_spec (v j).stage)
      (fun w z => ((v j).origin.basis_value (v j).stage z).symm ▸ (v j).origin.basis_short (v j).stage w z)
      ((v j).origin.basis_product (v j).stage) (one j) (oneEq j) (Classical.choice inferInstance)
      q.2.1 q.1.2
    have fail := (Alg.wp_mono_laws (t := fullPlaneAttempt (m j) (k j) (C j) (T j) (one j)
      (writtenImprovementPlaneQuery q.1.1 q.1.2)) (gaussBits_subset cs) le_rfl le_rfl).trans cert.2
    have cost := (boundTrial j).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right (R i) (jq i q h)))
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
    (serve := fullInstanceServing (x i)) (L := L) (c := price) e
    (fun q h => (attempt i q (asked q h)).2) (fun q h => by
      simpa only [price,ENNReal.add_sub_cancel_right ENNReal.one_ne_top] using (attempt i q (asked q h)).1)
  have close : (fullInstanceRun (x i)).events L ≤ price * (E i : ℝ≥0∞) := by
    unfold fullInstanceRun instanceFiltrationWith smoothRealExact fullInstanceReal fullRealFiltration smoothFiltrationRun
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

/-- The numerical room follows from the fixed module rank. It is not
an input promise for the closed oracle algorithm. -/
theorem fullSchedulerFixedRank_events {Γ : Ctx} {x : Γ.ι → SmoothTotientInstance} (cs R : ℕ)
    (data : Poly Γ fun i => (x i).input) (rank : ∀ i, (x i).rank ≤ R) :
    ∃ P, PBd Γ P ∧ ∀ i,
      let N := (x i).origin.conductor.totient
      let events := scheduledPlaneEvents N (x i).degree (x i).origin.conductor (chooseBlock N)
      (fullInstanceRun (x i)).events (gaussBits cs) ≤ (P i * (events+1) : ℕ) := by
  obtain ⟨C,d,room⟩ := schedulerRoom_polynomial fullPlaneExponent (R+R)
  obtain ⟨hm,_,_,_,_⟩ := setup_poly data
  apply fullInstanceRun_events cs data
  refine ((PBd.const C).mul (hm.bd.pow d)).of_le ?_
  intro i
  have deg := fullInstance_degree_le_totient (x i)
  have cap := deg.trans (Nat.totient_le _)
  exact room (by have := (x i).origin.large; omega) cap (Nat.add_le_add (rank i) (rank i))
    (fullInstanceParameters (x i))

end SubexponentialFiltration
