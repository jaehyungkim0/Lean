import SubexponentialFiltration.PackedInstance
import SubexponentialFiltration.PackedPlaneWidth
import SubexponentialFiltration.SchedulerRoom

namespace SubexponentialFiltration

open QL QL.P01 QL.Approx QL.Boot PrimeFiltration OneField
open SmoothTotientInstance

set_option maxHeartbeats 5300000 in
/-- All sampling requests of the actual filtration program are polynomially
encoded in the lattice input and the outer scheduler room. No storage or
time allowance for the block search occurs in this bound. -/
theorem packedInstanceRun_width {Γ : Ctx} {x : Γ.ι → SmoothTotientInstance} (cs : ℕ)
    (data : Poly Γ (fun i => (x i).input))
    (budget : PBd Γ (fun i => smoothFiltrationRoom (fullInstanceParameters (x i)))) :
    ∃ Z, PBd Γ Z ∧ ∀ i,
      (packedInstanceRun (x i)).Asks (baseAns cs) (fun q => (InterfaceCode.q q).size ≤ Z i) := by
  obtain ⟨feas,_,_,_,_⟩ := fullInstanceForward_resources cs data budget
  obtain ⟨W,hW,asks⟩ := feas.asks
  let seen (i : Γ.ι) (q : FullPlaneQuery (x i)) :=
    (fullInstanceForward (x i)).Asked ((baseAns cs).add (fullPlaneService (x i))) (.inr q)
  have small : Small Γ (fun i => FullPlaneQuery (x i)) seen := by
    refine .of_le hW fun i q asked => ?_
    change (enc q.1).size ≤ W i
    exact (Nat.le_add_left ..).trans (asks i (.inr q) asked)
  let Δ := Γ.ext (fun i => FullPlaneQuery (x i)) seen
  let v (p : Δ.ι) := x p.1
  let q (p : Δ.ι) := p.2.1
  let o (p : Δ.ι) := (v p).origin
  have cdata : Poly Δ fun p => (v p).input := data.weaken
  obtain ⟨hp,hg,_,_,_⟩ := setup_poly cdata
  have origin : Poly Δ o := (hp.mk hg).of_enc (fun _ => rfl)
  have hq : Poly Δ fun p => (q p).1 := Poly.var
  let w (p : Δ.ι) := writtenImprovementPlaneQuery (q p).1.1 (q p).1.2
  have written : Poly Δ w := writtenImprovementPlaneQuery_poly hq.fst hq.snd
  have valid (p : Δ.ι) : ValidShear (w p) := by
    let r := writtenImprovementPlaneRead ((o p).rationalBasis (weakTowerStage (o p)))
      (q p).1.1 (q p).2.1 (q p).1.2
    exact ⟨r.r_pow,r.x_pow,r.one_le_x⟩
  obtain ⟨Q,hQ,child⟩ := packedPlaneReply_width cs origin written valid
  obtain ⟨Y,hY,short⟩ := hQ.of_ext small
  refine ⟨fun i => max (W i) (Y i), hW.max hY, fun i => ?_⟩
  unfold packedInstanceRun instanceFiltrationWith smoothRealExact packedInstanceReal smoothFiltrationRun
  refine Alg.Asks.bind (Alg.Asks.bind ?_ (fun _ _ => .step)) (fun _ _ => .step)
  refine Alg.Asks.answer_asked (t := fullInstanceForward (x i))
    (fun q _ => packedInstanceService_sure (x i) q (baseAns cs)) ?_ ?_
  · intro r asked
    exact (Nat.le_add_left ..).trans ((asks i (.inl r) asked).trans (le_max_left ..))
  · intro r asked
    exact (child ⟨i,r,asked⟩).mono fun _ h => h.trans ((short i r asked).trans (le_max_right ..))

end SubexponentialFiltration
