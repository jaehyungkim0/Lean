import SubexponentialFiltration.PackedLine
import SubexponentialFiltration.PackedPlaneAttempt
import SubexponentialFiltration.PackedValueGuarantee

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField Matrix Module NumberField

noncomputable def packedSamplingDimension (o : SmoothTowerOrigin) :=
  max (weakTowerDimension o)
    ((4*valueLastIndex o.conductor.totient valueDegreeExponent+1)*weakTowerDegree o)

theorem packedScheduledPlane_onInstance (o : SmoothTowerOrigin) (cs : ℕ)
    (r : GeneralPlaneRequest (weakTowerDegree o)) :
    (packedScheduledPlane o r).Asks (baseAns cs) (OnInstance (packedSamplingDimension o)) := by
  classical
  by_cases v : ValidGeneralPlane (o.rationalBasis (weakTowerStage o)) r
  · rw [packedScheduledPlane_valid o r v]
    let q : WeakTowerQuery (weakInstanceDepth o) :=
      ⟨⟨o,weakInstanceDepth o,r⟩,⟨le_rfl,v⟩,rfl⟩
    exact (weakTowerRun_onInstance cs _ q).mono (OnInstance.mono (le_max_left ..))
  · unfold packedScheduledPlane
    rw [dite_eq_right v]
    exact .pure

set_option maxHeartbeats 3500000 in
theorem packedValue_onInstance (o : SmoothTowerOrigin) (cs : ℕ)
    (x : WrittenLattice (weakTowerDegree o) 2) (U : LatData (o.field (weakTowerStage o)) (Fin 2))
    (enc : IsEncodingOf (o.rationalBasis (weakTowerStage o)) x U.lat) (degree : U.lat.deg ≤ 0) :
    (packedValue o x).Asks (baseAns cs) (OnInstance (packedSamplingDimension o)) := by
  let s := weakTowerStage o
  let A := weakInstanceQuality o (weakInstanceDepth o)
  have hA : 1 ≤ A := by unfold A weakInstanceQuality weakQualityAt; exact Nat.one_le_two_pow
  obtain ⟨hN,hn,hm⟩ := weakTowerOrigin_arithmetic o
  obtain ⟨h₀,upper,_,grow,fast,_⟩ := (Classical.choose_spec uniformValue_parameters).2
    (A := A) hN (Nat.succ_pos _) hn (NeZero.pos _) hm hA (scheduledPlaneFactor_bound hN)
  unfold packedValue planeValueGrid
  apply Alg.Asks.firstSome
  intro j _
  let X := valueGrid (weakTowerDegree o) j
  let t := packedValueBody o x X
  have plain := valueProbeBody_asks o.primitive (o.basis s) (o.basis_value s) (o.coordinates s)
    (o.basis_coordinates s) (fun v a => (o.basis_value s a).symm ▸ o.basis_short s v a)
    (o.basis_product s) (o.unit s) (o.basis_unit s) U x enc (Classical.choice inferInstance)
    (h₀.trans upper) hA (weakQualityAt_pow _ _ _ _ _) degree (valueGrid_one (weakTowerDegree o) j)
    grow fast ((baseAns cs).add (packedPlaneAnswers o))
  have closed : (t.answer (packedScheduledPlane o)).Asks (baseAns cs) (OnInstance (packedSamplingDimension o)) := by
    exact Alg.Asks.answer_asked (fun r _ => packedScheduledPlane_sure o r (baseAns cs))
      (fun r asked => OnInstance.mono (le_max_right ..) r (plain (.inl r) asked))
      (fun r _ => packedScheduledPlane_onInstance o cs r)
  exact closed.bind (fun _ _ => .step)

theorem packedChart_onInstance (o : SmoothTowerOrigin) (cs p a tries e : ℕ) [Fact p.Prime]
    (coprime : ¬ p ∣ o.conductor) (split : o.conductor ∣ p-1)
    (root : a < p ∧ IsPrimitiveRoot (a : ZMod p) o.conductor)
    (x : WrittenLattice (weakTowerDegree o) 2) (U : LatData (o.field (weakTowerStage o)) (Fin 2))
    (enc : IsEncodingOf (o.rationalBasis (weakTowerStage o)) x U.lat) (degree : U.lat.deg ≤ 0) (t : ResidueLine) :
    (packedChart o p a tries x e t).Asks (baseAns cs) (OnInstance (packedSamplingDimension o)) := by
  obtain ⟨V,encV,dV⟩ := packedChartLattice_spec o p a e coprime split root x U enc degree t
  have calls := packedValue_onInstance o cs _ V encV dV
  unfold packedChart amplifyValueLoop
  exact Alg.Asks.forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => calls.bind (fun _ _ => .step))

theorem packedWrittenCharts_onInstance (o : SmoothTowerOrigin) (cs p tries depth : ℕ) [Fact p.Prime]
    (coprime : ¬ p ∣ o.conductor) (split : o.conductor ∣ p-1)
    (x : WrittenLattice (weakTowerDegree o) 2) (U : LatData (o.field (weakTowerStage o)) (Fin 2))
    (enc : IsEncodingOf (o.rationalBasis (weakTowerStage o)) x U.lat) (degree : U.lat.deg ≤ 0) :
    (packedWrittenCharts o p tries depth x).Asks (baseAns cs) (OnInstance (packedSamplingDimension o)) := by
  unfold packedWrittenCharts
  apply Alg.Asks.mapTry
  intro a mem
  have score e t := packedChart_onInstance o cs p a tries e coprime split (mem_splitRootList.mp mem) x U enc degree t
  unfold trackResidueLineLoop
  have select l e : (selectResidueChart l (packedChart o p a tries x e)).Asks (baseAns cs)
      (OnInstance (packedSamplingDimension o)) :=
    (Alg.Asks.mapTry (fun r _ => score e r)).bind (fun _ _ => .step)
  apply Alg.Asks.bind (select _ 1)
  intro r _
  refine Alg.Asks.forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) ?_
  intro u j v prev _ _
  cases prev with
  | none => exact .pure
  | some t => exact select _ (j+1)

theorem packedPlaneReply_onInstance (o : SmoothTowerOrigin) (cs : ℕ)
    (w : WrittenShearQuery (weakTowerDegree o)) (valid : ValidShear w) :
    (packedPlaneReply o w).Asks (baseAns cs) (OnInstance (packedSamplingDimension o)) := by
  let s := weakTowerStage o
  let m := o.conductor
  let p := leastCyclotomicSplitPrime m
  let _prime : Fact p.Prime := ⟨(leastCyclotomicSplitPrime_spec m).1⟩
  let q := decodeShear (o.rationalBasis s) w valid
  let x := tableWrittenFreePlane (o.multiplication s) (o.unit s) w
  let depth := reconstructionDepth (writtenMinorHeight m (o.multiplication s) x)
  have enc := decodeShear_freePlane (o.basis_product s) (o.basis s) (o.basis_value s) _ (o.basis_unit s) w valid
  have chart := packedWrittenCharts_onInstance o cs p (chartRetryCount m p depth) depth
    (leastCyclotomicSplitPrime_coprime m) (leastCyclotomicSplitPrime_spec m).2 x q.data enc (deg_plane q.r_pos q.t).le
  unfold packedPlaneReply packedPlaneAttempt
  apply Alg.Asks.retry
  apply Alg.Asks.bind (packedScheduledPlane_onInstance o cs _)
  rintro (_ | _) _
  · exact (chart.bind (fun _ _ => .step)).bind (fun _ _ => .pure)
  · exact .pure

end SubexponentialFiltration
