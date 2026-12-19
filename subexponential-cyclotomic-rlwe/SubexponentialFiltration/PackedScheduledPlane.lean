import SubexponentialFiltration.WeakTowerFeas

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

noncomputable def packedScheduledPlane (o : SmoothTowerOrigin) (r : GeneralPlaneRequest (weakTowerDegree o)) :
    Alg SamplingAndCoins (Option (WrittenPlaneForm (weakTowerDegree o))) := by
  classical
  exact if h : ValidGeneralPlane (o.rationalBasis (weakTowerStage o)) r then
    weakTowerProgram.run (weakInstanceDepth o) ⟨⟨o,weakInstanceDepth o,r⟩,⟨le_rfl,h⟩,rfl⟩
  else Alg.pure none

theorem packedScheduledPlane_valid (o : SmoothTowerOrigin) (r : GeneralPlaneRequest (weakTowerDegree o))
    (v : ValidGeneralPlane (o.rationalBasis (weakTowerStage o)) r) :
    packedScheduledPlane o r =
      weakTowerProgram.run (weakInstanceDepth o) ⟨⟨o,weakInstanceDepth o,r⟩,⟨le_rfl,v⟩,rfl⟩ := by
  unfold packedScheduledPlane
  rw [dite_eq_left v]

theorem packedScheduledPlane_sure (o : SmoothTowerOrigin) (r : GeneralPlaneRequest (weakTowerDegree o))
    (ans : AllowedAnswers SamplingAndCoins) :
    (packedScheduledPlane o r).Sure ans (certifiedPlaneAnswers (o.rationalBasis (weakTowerStage o))
      (o.multiplication (weakTowerStage o)) (weakInstanceQuality o (weakInstanceDepth o)) r) := by
  classical
  by_cases v : ValidGeneralPlane (o.rationalBasis (weakTowerStage o)) r
  · rw [packedScheduledPlane_valid o r v]
    exact weakTowerRun_sure_for ans _ _
  · unfold packedScheduledPlane
    rw [dite_eq_right v]
    exact .pure (by simp [certifiedPlaneAnswers])

set_option maxHeartbeats 1000000 in
theorem packedScheduledPlane_wp (o : SmoothTowerOrigin) (r : GeneralPlaneRequest (weakTowerDegree o))
    (v : ValidGeneralPlane (o.rationalBasis (weakTowerStage o)) r)
    (L : Laws SamplingAndCoins) (f : Option (WrittenPlaneForm (weakTowerDegree o)) → ℝ≥0∞) :
    (packedScheduledPlane o r).wp (L.fn 0) 0 f =
      (scheduledPlane o.conductor.totient o.conductor (weakInstanceBlock o)
        (o.coordinates (weakTowerStage o)) (o.multiplication (weakTowerStage o)) (o.unit (weakTowerStage o)) r).wp
        (L.fn 0) 0 f := by
  rw [packedScheduledPlane_valid o r v]
  let j := weakInstanceDepth o
  let q : WeakTowerQuery j := ⟨⟨o,j,r⟩,⟨le_rfl,v⟩,rfl⟩
  change (weakTowerProgram.run j q).wp (L.fn 0) 0 f = _
  convert weakTowerRun_wp L j q f using 1
  unfold scheduledPlane weakPlaneRun weakTowerRaw
  rfl

theorem packedScheduledPlane_events (o : SmoothTowerOrigin) (r : GeneralPlaneRequest (weakTowerDegree o)) :
    (packedScheduledPlane o r).events (.on ⊤) ≤ weakTowerEventBound o (weakInstanceDepth o) := by
  classical
  by_cases v : ValidGeneralPlane (o.rationalBasis (weakTowerStage o)) r
  · rw [packedScheduledPlane_valid o r v]
    exact weakTowerRun_events _ _
  · unfold packedScheduledPlane
    rw [dite_eq_right v]
    simp [Alg.events]

theorem packedScheduledPlane_brisk {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {r : ∀ i, GeneralPlaneRequest (weakTowerDegree (o i))}
    (cs : ℕ) (origin : Poly Γ o) (written : Poly Γ r)
    (valid : ∀ i, ValidGeneralPlane ((o i).rationalBasis (weakTowerStage (o i))) (r i))
    (block : PBd Γ (fun i => 2^(weakInstanceBlock (o i)+1)))
    (events : PBd Γ (fun i => weakTowerEventBound (o i) (weakInstanceDepth (o i)))) :
    Brisk Γ (fun _ => baseAns cs) (fun i => packedScheduledPlane (o i) (r i)) := by
  obtain ⟨hm,_,hn,_,_,_⟩ := weakTowerOrigin_fields_poly origin
  have hN := Poly.un_totient hm
  have hk := chooseBlock_polyU hN
  have depth := weakQualityDepth_polyU weakGainExponent hN.toPoly hn hm.toPoly hk.toPoly
  let q (i : Γ.ι) : WeakTowerQuery (weakInstanceDepth (o i)) :=
    ⟨⟨o i,weakInstanceDepth (o i),r i⟩,⟨le_rfl,valid i⟩,rfl⟩
  have data : Poly Γ (fun i => (q i).1) :=
    Poly.sigma_mk (τ := fun _ o => ℕ × GeneralPlaneRequest (weakTowerDegree o))
      origin (depth.toPoly.mk written)
  exact (weakTowerRun_brisk cs data block events).congr
    (fun i => (packedScheduledPlane_valid (o i) (r i) (valid i)).symm)

end SubexponentialFiltration
