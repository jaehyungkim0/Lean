import SubexponentialFiltration.PackedLine
import SubexponentialFiltration.FullPlane

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField Matrix Module NumberField

noncomputable def packedPlaneAttempt (o : SmoothTowerOrigin)
    (w : WrittenShearQuery (weakTowerDegree o)) : Alg SamplingAndCoins (Option (WrittenPlaneReply (weakTowerDegree o))) :=
  let s := weakTowerStage o
  let T := o.multiplication s
  let one := o.unit s
  let p := leastCyclotomicSplitPrime o.conductor
  let _prime : Fact p.Prime := ⟨(leastCyclotomicSplitPrime_spec o.conductor).1⟩
  (packedScheduledPlane o (tableWrittenFreePlane T one w,4*w.2.2)).bind fun out =>
    match out with
    | some H => Alg.pure (some (.inl H))
    | none => (packedLine o p w).bind fun b => Alg.pure (b.map Sum.inr)

noncomputable def packedPlaneReply (o : SmoothTowerOrigin) (w : WrittenShearQuery (weakTowerDegree o)) :
    Alg SamplingAndCoins (WrittenPlaneReply (weakTowerDegree o)) :=
  Alg.retry (packedPlaneAttempt o w)

theorem leastCyclotomicSplitPrime_coprime (m : ℕ) [NeZero m] :
    ¬ leastCyclotomicSplitPrime m ∣ m := by
  let p := leastCyclotomicSplitPrime m
  obtain ⟨prime,split⟩ := leastCyclotomicSplitPrime_spec m
  intro divides
  have dv := divides.trans split
  have lt : p-1 < p := Nat.sub_lt prime.pos (by decide)
  exact (not_le_of_gt lt) (Nat.le_of_dvd (by have h := prime.two_le; omega) dv)

set_option maxHeartbeats 3800000 in
theorem packedPlaneAttempt_feas {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {w : ∀ i, WrittenShearQuery (weakTowerDegree (o i))} (cs : ℕ)
    (origin : Poly Γ o) (written : Poly Γ w) (valid : ∀ i, ValidShear (w i))
    (block : PBd Γ (fun i => 2^(weakInstanceBlock (o i)+1)))
    (events : PBd Γ (fun i => weakTowerEventBound (o i) (weakInstanceDepth (o i)))) :
    Feas Γ (fun _ => baseAns cs) (fun i => packedPlaneAttempt (o i) (w i)) := by
  let s i := weakTowerStage (o i)
  let m i := (o i).conductor
  let T i := (o i).multiplication (s i)
  let one i := (o i).unit (s i)
  let p i := leastCyclotomicSplitPrime (m i)
  let : ∀ i, Fact (p i).Prime := fun i => ⟨(leastCyclotomicSplitPrime_spec (m i)).1⟩
  let x i := tableWrittenFreePlane (T i) (one i) (w i)
  let X i := 4*(w i).2.2
  have ⟨hm,_,hn,_,hT,ho⟩ := weakTowerOrigin_fields_poly origin
  have hx : Poly Γ x := tableWrittenFreePlane_poly hn hT ho written
  have Xp : Poly Γ X := (QL.Poly.const (4 : ℚ)).rat_mul written.snd.snd
  have Xone i : 1 ≤ X i := by have := (valid i).2.2; dsimp [X]; linarith
  let q i := decodeShear ((o i).rationalBasis (s i)) (w i) (valid i)
  have good i : ValidGeneralPlane ((o i).rationalBasis (s i)) (x i,X i) :=
    ⟨Xone i,(q i).data,decodeShear_freePlane ((o i).basis_product (s i)) ((o i).basis (s i))
      ((o i).basis_value (s i)) _ ((o i).basis_unit (s i)) _ (valid i), (deg_plane (q i).r_pos (q i).t).le⟩
  have form := packedScheduledPlane_brisk cs origin (hx.mk Xp) good block events
  have psize : PolyU Γ p := PolyU.of_bd (cyclotomic_splitPrime_poly hm (fun i => (o i).large.le))
    (by
      obtain ⟨e,le⟩ := cyclotomic_splitPrime_polynomial
      exact (hm.bd.pow e).of_le (fun i => le _ ((o i).large.le)))
  have line := packedLine_feas cs origin written valid block events psize
    (fun i => leastCyclotomicSplitPrime_coprime (m i)) (fun i => (leastCyclotomicSplitPrime_spec (m i)).2)
  unfold packedPlaneAttempt
  apply form.anyPace.bind
  let Δ := Γ.ext (fun i => Option (WrittenPlaneForm (weakTowerDegree (o i))))
    (fun i a => (packedScheduledPlane (o i) (x i,X i)).Out (baseAns cs) a)
  have answer : Poly Δ (fun i => i.2.1) := Poly.var
  let missing (i : Δ.ι) := (packedLine (o i.1) (p i.1) (w i.1)).bind fun b =>
    Alg.pure (b.map (Sum.inr (α := WrittenPlaneForm (weakTowerDegree (o i.1)))))
  let found (i : Δ.ι) (H : WrittenPlaneForm (weakTowerDegree (o i.1))) :
      Alg SamplingAndCoins (Option (WrittenPlaneReply (weakTowerDegree (o i.1)))) := Alg.pure (some (.inl H))
  have empty : Feas (Δ.sub (fun i => i.2.1 = none)) (fun _ => baseAns cs) (fun i => missing i.1) :=
    line.weaken.weakenSub.bind (.pure (Poly.option_map Poly.var Poly.var.inr))
  refine (Feas.option_elim (t := missing) (f := found) answer empty (.pure Poly.var.inl.some)).congr ?_
  intro i
  cases i.2.1 <;> rfl

end SubexponentialFiltration
