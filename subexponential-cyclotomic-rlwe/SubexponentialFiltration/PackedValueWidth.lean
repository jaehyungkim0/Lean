import SubexponentialFiltration.PackedValue
import SubexponentialFiltration.PackedScheduledWidth

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

set_option maxHeartbeats 2200000 in
theorem packedValue_width {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {x : ∀ i, WrittenLattice (weakTowerDegree (o i)) 2} (cs : ℕ)
    (origin : Poly Γ o) (written : Poly Γ x)
    (valid : ∀ i, ∃ U : LatData ((o i).field (weakTowerStage (o i))) (Fin 2),
      IsEncodingOf ((o i).rationalBasis (weakTowerStage (o i))) (x i) U.lat ∧ U.lat.deg ≤ 0) :
    ∃ Z, PBd Γ Z ∧ ∀ i, (packedValue (o i) (x i)).Asks (baseAns cs)
      (fun q => (InterfaceCode.q q).size ≤ Z i) := by
  let Δ := packedValueGridCtx o x
  let body (p : Δ.ι) := packedValueBody (o p.1) (x p.1) (valueGrid (weakTowerDegree (o p.1)) p.2.1)
  let seen (p : Δ.ι) r := (body p).Asked ((baseAns cs).add (packedPlaneAnswers (o p.1))) (.inr r)
  obtain ⟨W,hW,asks⟩ := (packedValueOpen_feas cs origin written valid).asks
  have small : Small Δ (fun p => GeneralPlaneRequest (weakTowerDegree (o p.1))) seen :=
    .of_le hW fun p r asked => (Nat.le_add_left ..).trans (asks p (.inr r) asked)
  let Ξ := Δ.ext (fun p => GeneralPlaneRequest (weakTowerDegree (o p.1))) seen
  have request : Poly Ξ fun q => q.2.1 := Poly.var
  obtain ⟨X,hX,child⟩ := packedScheduledPlane_width cs (Γ := Ξ) origin.weaken.weaken request
  obtain ⟨Y,hY,short⟩ := hX.of_ext small
  obtain ⟨_,_,hn,_,hT,_⟩ := weakTowerOrigin_fields_poly origin
  have horizon := valueHorizon_poly hn hT written
  obtain ⟨Z,hZ,bound⟩ := (hW.max hY).of_ext (Small.nat_le horizon.toPoly)
  refine ⟨Z,hZ,fun i => ?_⟩
  unfold packedValue planeValueGrid
  apply Alg.Asks.firstSome
  intro j mem
  have hj : j ≤ valueHorizon ((o i).multiplication (weakTowerStage (o i))) (x i) := by
    rw [List.mem_range] at mem
    omega
  let p : Δ.ι := ⟨i,j,hj⟩
  have close : ((body p).answer (packedScheduledPlane (o i))).Asks (baseAns cs)
      (fun q => (InterfaceCode.q q).size ≤ Z i) := by
    refine Alg.Asks.answer_asked (fun q _ => packedScheduledPlane_sure (o i) q (baseAns cs)) ?_ ?_
    · intro q asked
      exact (Nat.le_add_left ..).trans ((asks p (.inl q) asked).trans
        ((le_max_left ..).trans (bound i j hj)))
    · intro q asked
      exact (child ⟨p,q,asked⟩).mono fun a h =>
        h.trans ((short p q asked).trans ((le_max_right ..).trans (bound i j hj)))
  exact close.bind (fun _ _ => .step)

end SubexponentialFiltration
