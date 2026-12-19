import SubexponentialFiltration.WeakTowerSampling
import SubexponentialFiltration.PackedScheduledPlane

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField

theorem packedScheduledPlane_width {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {r : ∀ i, GeneralPlaneRequest (weakTowerDegree (o i))}
    (cs : ℕ) (origin : Poly Γ o) (input : Poly Γ r) :
    ∃ Z, PBd Γ Z ∧ ∀ i, (packedScheduledPlane (o i) (r i)).Asks (baseAns cs)
      (fun q => (InterfaceCode.q q).size ≤ Z i) := by
  obtain ⟨H,hH,free⟩ := weakTowerFreeSize origin
  obtain ⟨e,width⟩ := weakTowerRun_querySize cs
  obtain ⟨hm,_,hn,_,_,_⟩ := weakTowerOrigin_fields_poly origin
  have hN := Poly.un_totient hm
  have hk := chooseBlock_polyU hN
  have hd := (weakQualityDepth_polyU weakGainExponent hN.toPoly hn hm.toPoly hk.toPoly).bd
  let X i := max (H i) (leafCount (r i))
  have hX : PBd Γ X := hH.max input.un_leafCount.bd
  let Z i := (leafCount (o i)+(2*weakInstanceDepth (o i)+3)+X i+3)^e
  have hZ : PBd Γ Z :=
    (((origin.un_leafCount.bd.add (((PBd.const 2).mul hd).add (.const 3))).add hX).add (.const 3)).pow e
  refine ⟨Z,hZ,fun i => ?_⟩
  classical
  by_cases good : ValidGeneralPlane ((o i).rationalBasis (weakTowerStage (o i))) (r i)
  · rw [packedScheduledPlane_valid _ _ good]
    let q : WeakTowerQuery (weakInstanceDepth (o i)) :=
      ⟨⟨o i,weakInstanceDepth (o i),r i⟩,⟨le_rfl,good⟩,rfl⟩
    exact width (o i) (X i) (fun a ha => (free i a ha).trans (le_max_left ..)) _ q rfl (le_max_right ..)
  · unfold packedScheduledPlane
    rw [dite_eq_right good]
    exact .pure

end SubexponentialFiltration
