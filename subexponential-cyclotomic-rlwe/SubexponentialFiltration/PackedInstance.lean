import SubexponentialFiltration.PackedPlaneGuarantee
import SubexponentialFiltration.FullSchedulerResources

namespace SubexponentialFiltration

open QL QL.P01 QL.Approx QL.Boot PrimeFiltration OneField Matrix Module NumberField
open SmoothTotientInstance

noncomputable def packedInstanceService (i : SmoothTotientInstance) (q : FullPlaneQuery i) :=
  packedPlaneReply i.origin (writtenImprovementPlaneQuery q.1.1 q.1.2)

noncomputable def packedInstanceReal (i : SmoothTotientInstance)
    (x : WrittenLattice i.degree (i.rank+i.rank)) : Alg SamplingAndCoins (List (List (List ℤ))) :=
  smoothFiltrationRun (fullInstanceParameters i) (i.origin.rationalBasis i.stage)
    (i.origin.multiplication i.stage) (i.origin.integralCoordinates i.stage) x (packedInstanceService i)

noncomputable def packedInstanceRun (i : SmoothTotientInstance) :=
  instanceFiltrationWith i (packedInstanceReal i)

theorem packedInstanceService_sure (i : SmoothTotientInstance) (q : FullPlaneQuery i)
    (ans : AllowedAnswers SamplingAndCoins) : (packedInstanceService i q).Sure ans (fullPlaneService i q) := by
  have checked := packedPlaneAttempt_correct i.origin (Classical.choice inferInstance) q.2.1 q.1.2
  apply Alg.Sure.retry
  exact fun r out => checked.1 (some r) (out.mono (fun _ _ _ => trivial)) r rfl

theorem packedInstanceReal_sure (i : SmoothTotientInstance)
    (V : LatData (i.origin.field i.stage) (Fin (i.rank+i.rank)))
    (v : WrittenLattice i.degree (i.rank+i.rank))
    (enc : IsEncodingOf (i.origin.rationalBasis i.stage) v V.lat) :
    (packedInstanceReal i v).Sure ⊤ (IsFiltrationOver (i.origin.rationalBasis i.stage) v V.lat) := by
  exact smoothFiltrationRun_sure (p := i.origin.conductor) (fullInstanceParameters i)
    i.origin.primitive (i.origin.basis i.stage) (i.origin.integralCoordinates i.stage)
    (i.origin.integralCoordinates_spec i.stage)
    (fun w k => (i.origin.basis_value i.stage k).symm ▸ i.origin.basis_short i.stage w k)
    i.degree_le (i.origin.basis_product i.stage) V v enc (Classical.choice inferInstance) ⊤
    (packedInstanceService i) (fun q => packedInstanceService_sure i q ⊤)

theorem packedInstanceRun_sure (i : SmoothTotientInstance) :
    (packedInstanceRun i).Sure ⊤ i.valid := by
  intro out trace w read
  exact (instanceFiltrationWith_witness packedInstanceReal packedInstanceReal_sure i w read).2.2 out trace

set_option maxHeartbeats 7300000 in
theorem packedInstanceRun_feas {Γ : Ctx} {x : Γ.ι → SmoothTotientInstance} (cs : ℕ)
    (data : Poly Γ (fun i => (x i).input))
    (budget : PBd Γ (fun i => smoothFiltrationRoom (fullInstanceParameters (x i))))
    (block : PBd Γ (fun i => 2^(weakInstanceBlock (x i).origin+1)))
    (events : PBd Γ (fun i => weakTowerEventBound (x i).origin (weakInstanceDepth (x i).origin))) :
    Feas Γ (fun _ => baseAns cs) (fun i => packedInstanceRun (x i)) := by
  obtain ⟨hp,hg,_,hn,hr⟩ := setup_poly data
  obtain ⟨hN,hRows,hX,hG,hD,hT⟩ := blockCoordinates_poly data
  let r := hr.un_add hr
  have origin : Poly Γ (fun i => (x i).origin) := (hp.mk hg).of_enc (fun _ => rfl)
  have cert i := fullInstanceRun_witness (x i) (x i).witness (x i).witness_input
  have upper := (fullInstanceForward_resources cs data budget).1
  let Δ := Γ.query
    (fun i => smoothPlaneSig (x i).origin.conductor
      (schedulerCap fullPlaneExponent (x i).origin.conductor) (x i).degree)
    (fun i q => (fullInstanceForward (x i)).Asked ((baseAns cs).add (fullPlaneService (x i))) (.inr q))
  let o (i : Δ.ι) := (x i.1).origin
  let q (i : Δ.ι) := i.2.1
  have packet : Poly Δ (fun i => (q i).1) := Poly.query
  let w (i : Δ.ι) := writtenImprovementPlaneQuery (q i).1.1 (q i).1.2
  have written : Poly Δ w := writtenImprovementPlaneQuery_poly packet.fst packet.snd
  have valid (i : Δ.ι) : ValidShear (w i) := by
    let r := writtenImprovementPlaneRead ((x i.1).origin.rationalBasis (x i.1).stage)
      (q i).1.1 (q i).2.1 (q i).1.2
    exact ⟨r.r_pow,r.x_pow,r.one_le_x⟩
  have service : Feas Δ (fun _ => baseAns cs) (fun i => packedInstanceService (x i.1) (q i)) :=
    (packedPlaneAttempt_feas cs origin.weaken written valid block.weaken events.weaken).retry
  have solve : Feas Γ (fun _ => baseAns cs) (fun i => packedInstanceReal (x i) (x i).realInput.2) :=
    upper.answer service (fun i q _ => packedInstanceService_sure (x i) q (baseAns cs))
  have real := smoothRealExact_feas hN hn r hRows hD hT hX hG
    (fun i => (cert i).1) (fun _ => baseAns cs) (fun i => packedInstanceReal (x i)) solve
  unfold packedInstanceRun instanceFiltrationWith
  refine real.bind (.step [] (hermitianReadout_poly data.snd.snd.snd.fst.un_length.weaken
    (block_poly data).snd.weaken ?_))
  exact Poly.var.list_map (Poly.var.list_map Poly.var.ofFn_fun)

end SubexponentialFiltration
