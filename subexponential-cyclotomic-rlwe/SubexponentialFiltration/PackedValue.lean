import SubexponentialFiltration.AnswerPackedPlanes
import SubexponentialFiltration.PackedPlaneLaw
import SubexponentialFiltration.ValueProbeChild
import SubexponentialFiltration.GuardedPlaneAsks
import SubexponentialFiltration.ValueEvents
import SubexponentialFiltration.ChartArithmeticCost

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

noncomputable abbrev packedValueBody (o : SmoothTowerOrigin)
    (x : WrittenLattice (weakTowerDegree o) 2) (X : ℚ) :=
  valueProbeBody o.conductor (valueLastIndex o.conductor.totient valueDegreeExponent)
    (weakInstanceQuality o (weakInstanceDepth o)) (valueSwitchIndex o.conductor.totient valueDegreeExponent)
    (o.coordinates (weakTowerStage o)) (o.multiplication (weakTowerStage o)) (o.unit (weakTowerStage o)) x X

noncomputable def packedValue (o : SmoothTowerOrigin)
    (x : WrittenLattice (weakTowerDegree o) 2) : Alg SamplingAndCoins (Option ℚ) :=
  planeValueGrid (weakTowerDegree o) (valueHorizon (o.multiplication (weakTowerStage o)) x) fun X =>
    (packedValueBody o x X).answer (packedScheduledPlane o)

theorem packedValueBody_valid (o : SmoothTowerOrigin) (q : GeneralPlaneRequest (weakTowerDegree o))
    (v : ValidGeneralPlane (o.rationalBasis (weakTowerStage o)) q)
    (ans : AllowedAnswers (PlaneBodySig (weakTowerDegree o))) :
    (packedValueBody o q.1 q.2).Asks ans (Sum.elim (fun _ => True)
      (ValidGeneralPlane (o.rationalBasis (weakTowerStage o)))) := by
  let A := weakInstanceQuality o (weakInstanceDepth o)
  have hA : 0 < A := by unfold A weakInstanceQuality weakQualityAt; positivity
  have child := valueProbeBody_child (m := o.conductor) (J := valueLastIndex o.conductor.totient valueDegreeExponent)
    (j₀ := valueSwitchIndex o.conductor.totient valueDegreeExponent) hA (o.coordinates (weakTowerStage o)) (o.multiplication (weakTowerStage o))
    (o.unit (weakTowerStage o)) q ans
  refine child.mono (ok' := Sum.elim (fun _ => True)
    (ValidGeneralPlane (o.rationalBasis (weakTowerStage o)))) ?_
  intro r h
  cases r with
  | inl => trivial
  | inr r =>
    exact weakPlaneChild_valid (o.basis_product _) (o.basis _) (o.basis_value _) _ (o.basis_unit _)
      (NeZero.pos _) (Nat.succ_pos _) (weakQualityAt_pow _ _ _ _ _) v h

/-- Indices on the finite scale grid of the open value probe. -/
noncomputable abbrev packedValueGridCtx {Γ : Ctx} (o : Γ.ι → SmoothTowerOrigin)
    (x : ∀ i, WrittenLattice (weakTowerDegree (o i)) 2) : Ctx :=
  Γ.ext (fun _ => ℕ) (fun i j => j ≤ valueHorizon ((o i).multiplication (weakTowerStage (o i))) (x i))

set_option maxHeartbeats 6000000 in
theorem packedValueOpen_feas {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {x : ∀ i, WrittenLattice (weakTowerDegree (o i)) 2} (cs : ℕ)
    (origin : Poly Γ o) (written : Poly Γ x)
    (valid : ∀ i, ∃ U : LatData ((o i).field (weakTowerStage (o i))) (Fin 2),
      IsEncodingOf ((o i).rationalBasis (weakTowerStage (o i))) (x i) U.lat ∧ U.lat.deg ≤ 0) :
    Feas (packedValueGridCtx o x) (fun p => (baseAns cs).add (packedPlaneAnswers (o p.1)))
      (fun p => packedValueBody (o p.1) (x p.1) (valueGrid (weakTowerDegree (o p.1)) p.2.1)) := by
  obtain ⟨hm,hDim,hn,hD,hT,hone⟩ := weakTowerOrigin_fields_poly origin
  let s i := weakTowerStage (o i)
  let n i := (o i).index (s i)
  let A i := weakInstanceQuality (o i) (weakInstanceDepth (o i))
  let N i := (o i).conductor.totient
  let J i := valueLastIndex (N i) valueDegreeExponent
  let j₀ i := valueSwitchIndex (N i) valueDegreeExponent
  let U i := (valid i).choose
  let H i := valueHorizon ((o i).multiplication (s i)) (x i)
  have Hpoly : PolyU Γ H := valueHorizon_poly hn hT written
  let Δ := packedValueGridCtx o x
  have j : PolyU Δ (fun q => q.2.1) := PolyU.of_le Poly.var Hpoly.weaken (fun q => q.2.2)
  let X (p : Δ.ι) := valueGrid (weakTowerDegree (o p.1)) p.2.1
  have Xpoly : Poly Δ X := valueGrid_poly hn.toPoly.weaken j
  have hX (p : Δ.ι) : 1 ≤ X p := valueGrid_one _ _
  have hN := Poly.un_totient hm
  have k := chooseBlock_polyU hN
  have hdepth := weakQualityDepth_polyU weakGainExponent hN.toPoly hn hm.toPoly k.toPoly
  have hA := weakQuality_poly hN.toPoly hn hm.toPoly k.toPoly hdepth
  have hJ : PolyU Γ J := (gainDyadicBase_polyU hN).un_pow (4*valueDegreeExponent)
  have hj₀ : Poly Γ j₀ := ((gainDyadicBase_polyU hN).un_pow (2*valueDegreeExponent)).toPoly
  have pred : PolyU Γ n := (hn.un_sub (Poly.un_const 1)).congr
    (fun i => congrArg UnaryNumber.mk (Nat.add_sub_cancel _ _))
  have pos i : 1 ≤ A i := by
    unfold A weakInstanceQuality weakQualityAt
    exact Nat.one_le_two_pow
  have params i := (Classical.choose_spec uniformValue_parameters).2
    (A := A i) (weakTowerOrigin_arithmetic (o i)).1 (Nat.succ_pos _)
    (weakTowerOrigin_arithmetic (o i)).2.1 (NeZero.pos _) (weakTowerOrigin_arithmetic (o i)).2.2
    (pos i) (scheduledPlaneFactor_bound (weakTowerOrigin_arithmetic (o i)).1)
  exact valueProbeBody_feas (Γ := Δ) cs (fun i => (o i.1).primitive) (fun i => (o i.1).basis (s i.1))
      (fun i => (o i.1).basis_value (s i.1)) (fun i => (o i.1).basis_coordinates (s i.1))
      (fun i v a => ((o i.1).basis_value (s i.1) a).symm ▸ (o i.1).basis_short (s i.1) v a)
      (fun i => (o i.1).basis_product (s i.1)) (fun i => (o i.1).basis_unit (s i.1))
      (fun i => U i.1) (fun i => (valid i.1).choose_spec.1) (fun _ => Classical.choice inferInstance)
      (fun i => (params i.1).1.trans (params i.1).2.1) (fun i => pos i.1)
      (fun _ => weakQualityAt_pow _ _ _ _ _) (fun i => (valid i.1).choose_spec.2)
      hX (fun i => (params i.1).2.2.2.2.1) (fun i => (params i.1).2.2.2.1)
      hm.weaken pred.weaken hJ.weaken hj₀.weaken hDim.weaken hD.weaken hT.weaken hone.weaken
      written.weaken hA.weaken Xpoly

set_option maxHeartbeats 6000000 in
theorem packedValue_feas {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {x : ∀ i, WrittenLattice (weakTowerDegree (o i)) 2} (cs : ℕ)
    (origin : Poly Γ o) (written : Poly Γ x)
    (valid : ∀ i, ∃ U : LatData ((o i).field (weakTowerStage (o i))) (Fin 2),
      IsEncodingOf ((o i).rationalBasis (weakTowerStage (o i))) (x i) U.lat ∧ U.lat.deg ≤ 0)
    (block : PBd Γ (fun i => 2^(weakInstanceBlock (o i)+1)))
    (events : PBd Γ (fun i => weakTowerEventBound (o i) (weakInstanceDepth (o i)))) :
    Feas Γ (fun _ => baseAns cs) (fun i => packedValue (o i) (x i)) := by
  obtain ⟨_,_,hn,_,hT,_⟩ := weakTowerOrigin_fields_poly origin
  let Δ := packedValueGridCtx o x
  let X (p : Δ.ι) := valueGrid (weakTowerDegree (o p.1)) p.2.1
  have Hpoly := valueHorizon_poly hn hT written
  have raw := packedValueOpen_feas cs origin written valid
  refine planeValueGrid_feas hn.toPoly Hpoly (answerPackedPlanes_feas cs origin.weaken raw ?_ block.weaken events.weaken)
  intro i r asked
  exact packedValueBody_valid (o i.1) (x i.1,X i) ⟨valueGrid_one _ _,valid i.1⟩ _ (.inr r) asked

end SubexponentialFiltration
