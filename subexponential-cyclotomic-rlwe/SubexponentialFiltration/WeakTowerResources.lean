import SubexponentialFiltration.WeakTowerInputCost
import SubexponentialFiltration.ExpectedHostCost
import QL.Close.Vegas.Solves

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

theorem weakTowerBase_resources {Γ : Ctx} {q : Γ.ι → WeakTowerQuery 0}
    (cs : ℕ) (data : Poly Γ fun i => (q i).1)
    (blockTime : PBd Γ fun i => 2^(weakInstanceBlock (q i).1.1+1)) :
    Feas Γ (fun _ => baseAns cs) (fun i => weakTowerBase (q i)) := by
  let o (i : Γ.ι) := (q i).1.1
  let s i := weakTowerStage (o i)
  let U (i : Γ.ι) := (q i).2.1.2.2.choose
  let : ∀ i, NeZero (o i).conductor := fun _ => inferInstance
  obtain ⟨hp,hN,hn,_,hT,ho⟩ := weakTowerOrigin_fields_poly data.sigma_fst
  have n : PolyU Γ (fun i => (o i).index (s i)) :=
    (hn.un_sub (Poly.un_const 1)).congr (fun _ => congrArg UnaryNumber.mk (Nat.add_sub_cancel _ _))
  have hA : Poly Γ (fun i => (weakInstanceQuality (o i) 0 : ℚ)) :=
    (weakQuality_poly (Poly.un_totient hp).toPoly hn hp.toPoly (chooseBlock_polyU (Poly.un_totient hp)).toPoly
      (Poly.un_const 0)).rat_natCast
  unfold weakTowerBase
  exact classicalPlaneSeed_feas (U := U) cs (fun i => (o i).primitive) (fun i => (o i).basis (s i))
    (fun i => (o i).basis_value (s i)) (fun i => (o i).basis_short (s i))
    (fun i => (o i).basis_product (s i)) (fun i => (o i).basis_unit (s i))
    (fun _ => Classical.choice inferInstance) (fun i => (q i).2.1.2.2.choose_spec.1)
    hp n data.sigma_snd.snd hT ho (Poly.un_const 6) hA (chooseBlock_polyU (Poly.un_totient hp)) blockTime
    (fun i => by
      have large : 2 < (o i).conductor := (o i).large
      have hN : 2 ≤ (o i).conductor.totient :=
        Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos _)) (even_iff_two_dvd.mp (Nat.totient_even large))
      have := (block_parameter hN).1
      change 1 ≤ chooseBlock (o i).conductor.totient
      omega)

theorem weakTowerBase_querySize {Γ : Ctx} {q : Γ.ι → WeakTowerQuery 0}
    (cs : ℕ) (data : Poly Γ fun i => (q i).1) :
    Γ.Bdd fun i sz => (weakTowerBase (q i)).Asks (baseAns cs) (fun q => (InterfaceCode.q q).size ≤ sz) := by
  let o (i : Γ.ι) := (q i).1.1
  let s i := weakTowerStage (o i)
  let U (i : Γ.ι) := (q i).2.1.2.2.choose
  let : ∀ i, NeZero (o i).conductor := fun _ => inferInstance
  obtain ⟨hp,_,hn,_,hT,ho⟩ := weakTowerOrigin_fields_poly data.sigma_fst
  have n : PolyU Γ (fun i => (o i).index (s i)) :=
    (hn.un_sub (Poly.un_const 1)).congr (fun _ => congrArg UnaryNumber.mk (Nat.add_sub_cancel _ _))
  have hA : Poly Γ (fun i => (weakInstanceQuality (o i) 0 : ℚ)) :=
    (weakQuality_poly (Poly.un_totient hp).toPoly hn hp.toPoly (chooseBlock_polyU (Poly.un_totient hp)).toPoly
      (Poly.un_const 0)).rat_natCast
  unfold weakTowerBase
  exact classicalPlaneSeed_querySize (U := U) cs (fun i => (o i).primitive) (fun i => (o i).basis (s i))
    (fun i => (o i).basis_value (s i)) (fun i => (o i).basis_short (s i))
    (fun i => (o i).basis_product (s i)) (fun i => (o i).basis_unit (s i))
    (fun _ => Classical.choice inferInstance) (fun i => (q i).2.1.2.2.choose_spec.1)
    hp n data.sigma_snd.snd hT ho (Poly.un_const 6) hA

set_option maxHeartbeats 2900000 in
theorem weakTowerLocalBody_feas {Γ : Ctx} {j : Γ.ι → ℕ} {q : ∀ i, WeakTowerQuery (j i+1)}
    (cs : ℕ) (data : Poly Γ fun i => (q i).1) :
    Feas Γ (fun i => (baseAns cs).add
      (certifiedPlaneAnswers ((q i).1.1.rationalBasis (weakTowerStage (q i).1.1))
        ((q i).1.1.multiplication (weakTowerStage (q i).1.1)) (weakInstanceQuality (q i).1.1 (j i)))) fun i =>
      weakTowerLocalBody (j i) (q i) := by
  let o (i : Γ.ι) := (q i).1.1
  let s i := weakTowerStage (o i)
  let U (i : Γ.ι) := (q i).2.1.2.2.choose
  let : ∀ i, NeZero (o i).conductor := fun _ => inferInstance
  obtain ⟨hp,hDim,hn,hD₀,hT,ho⟩ := weakTowerOrigin_fields_poly data.sigma_fst
  have n : PolyU Γ (fun i => (o i).index (s i)) :=
    (hn.un_sub (Poly.un_const 1)).congr (fun _ => congrArg UnaryNumber.mk (Nat.add_sub_cancel _ _))
  have hN := Poly.un_totient hp
  let hk := chooseBlock_polyU hN
  have depth := weakQualityDepth_polyU weakGainExponent hN.toPoly hn hp.toPoly hk.toPoly
  have lt (i : Γ.ι) : j i < weakInstanceDepth (o i) := by
    have le := (q i).2.1.1
    have eq := (q i).2.2
    rw [eq] at le
    exact le
  have jBound := PolyU.of_le (data.sigma_snd.fst.nat_sub (QL.Poly.const 1)) depth (fun i => by
    rw [(q i).2.2,Nat.add_sub_cancel]; exact (lt i).le)
  have posJ : PolyU Γ j := jBound.congr (fun i => congrArg UnaryNumber.mk (by change (q i).1.2.1 - 1 = j i; rw [(q i).2.2,Nat.add_sub_cancel]))
  unfold weakTowerLocalBody
  exact scheduledPlaneBody_feas cs (fun i => (o i).primitive) (fun i => (o i).basis (s i))
    (fun i => (o i).basis_value (s i)) (fun i => (o i).basis_coordinates (s i))
    (fun i v a => ((o i).basis_value (s i) a).symm ▸ (o i).basis_short (s i) v a)
    (fun i => (o i).basis_product (s i)) (fun i => (o i).basis_unit (s i))
    U (fun i => (q i).2.1.2.2.choose_spec.1) (fun _ => Classical.choice inferInstance)
    (fun i => (q i).2.1.2.1) (fun i => (q i).2.1.2.2.choose_spec.2)
    (fun i => Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos _))
      (even_iff_two_dvd.mp (Nat.totient_even (o i).large))) lt
    hp n hN hk.toPoly posJ hDim hD₀ hT ho data.sigma_snd.snd.fst data.sigma_snd.snd.snd

set_option maxHeartbeats 2600000 in
theorem weakTowerBody_feas {Γ : Ctx} {j : Γ.ι → ℕ} {q : ∀ i, WeakTowerQuery (j i+1)}
    (cs : ℕ) (data : Poly Γ fun i => (q i).1) :
    Feas Γ (fun i => (baseAns cs).add (weakTowerCorrect (j i))) (fun i => weakTowerBody (j i) (q i)) := by
  let o (i : Γ.ι) := (q i).1.1
  let s i := weakTowerStage (o i)
  let ans (i : Γ.ι) := (baseAns cs).add
    (certifiedPlaneAnswers ((o i).rationalBasis (s i)) ((o i).multiplication (s i)) (weakInstanceQuality (o i) (j i)))
  let out (i : Γ.ι) := (baseAns cs).add (weakTowerCorrect (j i))
  let calls (i : Γ.ι) (r : (PlaneBodySig (weakTowerDegree (o i))).Query) :=
    (weakTowerLocalBody (j i) (q i)).Asked (ans i) r
  let forward (i : Γ.ι) := weakTowerForward (j i) (o i)
  have origin : Poly Γ o := data.sigma_fst
  have level : Poly Γ j := (data.sigma_snd.fst.nat_sub (QL.Poly.const 1)).congr
    (fun i => by rw [(q i).2.2,Nat.add_sub_cancel])
  obtain ⟨hp,_,hn,_,hT,ho⟩ := weakTowerOrigin_fields_poly origin
  have hN := Poly.un_totient hp
  have hk := chooseBlock_polyU hN
  have depth := weakQualityDepth_polyU weakGainExponent hN.toPoly hn hp.toPoly hk.toPoly
  have lev := PolyU.of_le level depth (fun i => by
    have eq := (q i).2.2
    have bound := (q i).2.1.1
    rw [eq] at bound
    exact (Nat.lt_of_succ_le bound).le)
  have hA : Poly Γ (fun i => (weakInstanceQuality (o i) (j i) : ℚ)) :=
    (weakQuality_poly hN.toPoly hn hp.toPoly hk.toPoly lev).rat_natCast
  have frame : Feas Γ ans (fun i => weakTowerLocalBody (j i) (q i)) :=
    weakTowerLocalBody_feas cs data
  unfold weakTowerBody
  refine frame.subst_asked (ans' := out) (h := forward) ?_
    (fun i r _ => weakTowerForward_sure cs (j i) (o i) r) ?_
  · refine Feas.query_add (Γ := Γ) (S := fun _ => SamplingAndCoins) (S' := fun i => generalPlaneSig (weakTowerDegree (o i)))
      (T := fun i => SamplingAndCoins ⊞ weakTowerSig (j i)) (ans := out) (P := calls) (h := forward) ?_ ?_
    · let Δ := Γ.query (fun _ => SamplingAndCoins) (fun i r => calls i (.inl r))
      let r (i : Δ.ι) := i.2.1
      have poly : PolyT Δ (fun i => InterfaceCode.q (r i)) := Poly.query
      obtain ⟨B,hB,bound⟩ := exists_answers cs poly.2
      exact Feas.ask ((PolyT.const _).cons poly) (Small.of_le hB (fun i a ha => bound i (r i) le_rfl a ha))
    · let Δ := Γ.query (fun i => generalPlaneSig (weakTowerDegree (o i))) (fun i r => calls i (.inr r))
      let r (i : Δ.ι) := i.2.1
      let v (i : Δ.ι) := weakTowerLocalBody_validChild (q i.1) i.2.2
      let packed (i : Δ.ι) : WeakTowerQuery (j i.1) := ⟨⟨o i.1,j i.1,r i⟩,v i,rfl⟩
      have hr : Poly Δ r := Poly.var
      have written : Poly Δ (fun i => (packed i).1) :=
        Poly.sigma_mk (τ := fun _ o => ℕ × GeneralPlaneRequest (weakTowerDegree o))
          origin.weaken (level.weaken.mk hr)
      have small : Small Δ (fun i => Option (WrittenPlaneForm (weakTowerDegree (o i.1))))
          (fun i => weakTowerCorrect (j i.1) (packed i)) :=
        certifiedPlaneAnswers_small (fun i => (o i.1).basis_product (s i.1))
          (fun i => (o i.1).basis_unit (s i.1)) (fun i => (o i.1).basis (s i.1))
          (fun i => (o i.1).basis_value (s i.1)) (fun _ => Classical.choice inferInstance)
          hn.weaken hT.weaken ho.weaken hr hA.weaken
      have ask : Feas Δ (fun i => out i.1) (fun i =>
          Alg.ask (S := SamplingAndCoins ⊞ weakTowerSig (j i.1)) (.inr (packed i))) :=
        Feas.ask ((PolyT.const _).cons written) small
      exact ask.congr (fun i => (weakTowerForward_inr (j i.1) (o i.1) (r i) (v i)).symm)
  · intro i r asked
    cases r with
    | inl => trivial
    | inr r =>
      change (weakTowerForward (j i) (o i) (.inr r)).Event
      rw [weakTowerForward_inr (j i) (o i) r (weakTowerLocalBody_validChild (q i) asked)]
      trivial

end SubexponentialFiltration
