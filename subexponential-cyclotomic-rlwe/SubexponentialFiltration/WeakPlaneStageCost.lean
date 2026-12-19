import SubexponentialFiltration.BinaryImproveCost
import SubexponentialFiltration.LiftShearCost
import SubexponentialFiltration.WrittenSeedCost
import SubexponentialFiltration.PlaneAnswerSize

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5800000 in
theorem weakPlaneStage_feas {Γ : Ctx} {m n J A R : Γ.ι → ℕ}
    (cs power : ℕ) {room : Γ.ι → ℕ} (space : PBd Γ room) [∀ i, NeZero (m i)]
    {ans : ∀ i, AllowedAnswers (generalPlaneSig (n i+1))}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {one : ∀ i, Fin (n i+1) → ℚ}
    (root : ∀ i, IsPrimitiveRoot (ζ i) (m i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB : ∀ i a, (B i a : F i) = θ i a)
    {D₀ : ∀ i, Matrix (Fin ((root i).powerBasis ℚ).dim) (Fin (n i+1)) ℚ}
    (cols : ∀ i a, (D₀ i).col a = ((root i).powerBasis ℚ).basis.equivFun ((B i a : F i) : K i))
    (short : ∀ i (v : Place (F i)) a, |v (B i a : F i)| ≤ m i)
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (F i) (Fin 2)) {x : ∀ i, WrittenLattice (n i+1) 2}
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (hJpos : ∀ i, 1 ≤ J i) (hRpos : ∀ i, 1 ≤ R i) (dim : ∀ i, (R i)^4 = 2*J i)
    (large : ∀ i, (R i)^4 ≤ A i) (dyadic : ∀ i, IsPow2 (A i : ℚ)) (degree : ∀ i, (U i).lat.deg ≤ 0)
    {X nextA : Γ.ι → ℚ} (hX : ∀ i, 1 ≤ X i)
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hJ : PolyU Γ J)
    (hN : PolyU Γ fun i => ((root i).powerBasis ℚ).dim)
    (hD₀ : Poly Γ D₀) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hAp : Poly Γ A) (hRp : Poly Γ R) (hXp : Poly Γ X) (hnext : Poly Γ nextA)
    (initial : Small Γ (fun i => Option (WrittenPlaneForm (n i+1))) (fun i => ans i (x i,X i)))
    (reply : ∀ i w a, ans i (tableWrittenFreePlane (T i) (one i) w,w.2.2) a →
      sizedPlaneAnswers (n i+1) power (room i) w (shearReply a)) :
    Feas Γ (fun i => (baseAns cs).add (ans i)) fun i =>
      weakPlaneStage (m i) (J i) (A i) (R i) (nextA i) (D₀ i) (T i) (one i) (x i,X i) := by
  let ok i := (baseAns cs).add (ans i)
  let ask (i : Γ.ι) := Alg.ask (S := PlaneBodySig (n i+1)) (.inr (x i,X i))
  let trial (i : Γ.ι) := (ask i).bind (guardGeneralForm (T i) (x i) (A i) (X i))
  let attempts i := binaryAttempts (J i)
  have ht : PolyU Γ attempts := (Poly.un_const 64).un_mul hJ.un_succ
  have hAsk : Feas Γ ok ask := generalPlaneAsk_feas (hx.mk hXp) initial
  have start : Feas Γ ok trial :=
    hAsk.bind (guardGeneralForm_feas hn.un_succ.weaken hT.weaken hx.weaken hAp.rat_natCast.weaken hXp.weaken Poly.var)
  let Δ := Γ.ext (fun i => WrittenPlaneForm (n i+1))
    (fun i H => (Alg.tries (attempts i) (trial i)).Out (ok i) (some H))
  let seed (i : Δ.ι) := writtenPlaneSeed (x i.1) i.2.1 (2*A i.1*X i.1)
  have data (i : Δ.ι) :
      ((U i.1).weylN (1 • ω 2 1)).IsMajorized (decodeWeylMajorant (θ i.1) ⟨_,seed i⟩).2 ∧
        (seed i).2.2 = 2*A i.1*X i.1 := by
    obtain ⟨a,_,accepted⟩ := Alg.out_bind.mp (Alg.out_tries i.2.2)
    have test := ((guardGeneralForm_sound (T i.1) (x i.1) (A i.1) (X i.1) a (ok i.1)) _
      accepted i.2.1 rfl).2
    obtain ⟨int,_,upper⟩ := (generalFormAccept_iff (table i.1) (B i.1) (hB i.1) (x i.1) (U i.1)
      (enc i.1) (v₀ i.1) i.2.1 (A i.1) (X i.1) (writtenParentRows_span (x i.1) (enc i.1))).mp test
    have hi : TotLe (i.2.1.map (θ i.1).equivFun.symm) (((2*A i.1*X i.1/2 : ℚ) : F i.1) • (U i.1).T) := by
      simpa only [show (2*(A i.1 : ℚ)*X i.1/2) = A i.1*X i.1 by ring] using upper
    have Apos : 0 < A i.1 := (pow_pos (hRpos i.1) (n := 4)).trans_le (large i.1)
    have scale : (0 : ℚ) < 2*A i.1*X i.1 := by
      have := zero_lt_one.trans_le (hX i.1)
      positivity
    exact writtenPlaneSeed_spec (θ i.1) (U i.1) (x i.1) (enc i.1) (v₀ i.1) i.2.1 _ scale int hi
  have hpSeed : Poly Δ seed := writtenPlaneSeed_poly hn.un_succ.weaken hx.weaken Poly.var
    (((QL.Poly.const (2 : ℚ)).rat_mul hAp.rat_natCast.weaken).rat_mul hXp.weaken)
  have raw := binaryImprove_feas (Γ := Δ) cs power space.weaken (fun i => root i.1) (fun i => B i.1)
    (fun i => hB i.1) (fun i => cols i.1) (fun i => short i.1) (fun i => table i.1) (fun i => unit i.1)
    (fun i => U i.1) (fun i => enc i.1) (fun i => v₀ i.1) (fun i => hJpos i.1) (fun i => hRpos i.1)
    (fun i => dim i.1) (fun i => large i.1) (fun i => dyadic i.1) (fun i => degree i.1) (fun i => hX i.1)
    (fun i => (data i).1) (fun i => (data i).2.le) hm.weaken hn.weaken hJ.weaken (Poly.un_const 18) ht.weaken
    hN.weaken hD₀.weaken hT.weaken ho.weaken hx.weaken hpSeed hAp.weaken hRp.weaken hXp.weaken
  have lift := liftShearCall_feas (Γ := Δ) cs power space.weaken hn.un_succ.weaken hT.weaken ho.weaken raw
    (fun i => reply i.1)
  unfold weakPlaneStage
  exact (Feas.tries ht start).andThen (lift.bind
    (guardGeneralForm_feas hn.un_succ.weaken.weaken hT.weaken.weaken hx.weaken.weaken
      hnext.weaken.weaken hXp.weaken.weaken Poly.var))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5800000 in
theorem weakPlaneStage_certified_feas {Γ : Ctx} {m n J A R : Γ.ι → ℕ}
    (cs : ℕ) [∀ i, NeZero (m i)]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {one : ∀ i, Fin (n i+1) → ℚ}
    (root : ∀ i, IsPrimitiveRoot (ζ i) (m i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB : ∀ i a, (B i a : F i) = θ i a)
    {D₀ : ∀ i, Matrix (Fin ((root i).powerBasis ℚ).dim) (Fin (n i+1)) ℚ}
    (cols : ∀ i a, (D₀ i).col a = ((root i).powerBasis ℚ).basis.equivFun ((B i a : F i) : K i))
    (short : ∀ i (v : Place (F i)) a, |v (B i a : F i)| ≤ m i)
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (F i) (Fin 2)) {x : ∀ i, WrittenLattice (n i+1) 2}
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (hJpos : ∀ i, 1 ≤ J i) (hRpos : ∀ i, 1 ≤ R i) (dim : ∀ i, (R i)^4 = 2*J i)
    (large : ∀ i, (R i)^4 ≤ A i) (dyadic : ∀ i, IsPow2 (A i : ℚ)) (degree : ∀ i, (U i).lat.deg ≤ 0)
    {X nextA : Γ.ι → ℚ} (hX : ∀ i, 1 ≤ X i)
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hJ : PolyU Γ J)
    (hN : PolyU Γ fun i => ((root i).powerBasis ℚ).dim)
    (hD₀ : Poly Γ D₀) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hAp : Poly Γ A) (hRp : Poly Γ R) (hXp : Poly Γ X) (hnext : Poly Γ nextA) :
    Feas Γ (fun i => (baseAns cs).add (certifiedPlaneAnswers (θ i) (T i) (A i))) fun i =>
      weakPlaneStage (m i) (J i) (A i) (R i) (nextA i) (D₀ i) (T i) (one i) (x i,X i) := by
  obtain ⟨power,reply⟩ := certifiedShear_capacity table unit B hB v₀ hn.un_succ hT ho hAp.rat_natCast
  exact weakPlaneStage_feas cs power (PBd.sz.add (.const 1)) root B hB cols short table unit U enc v₀
    hJpos hRpos dim large dyadic degree hX hm hn hJ hN hD₀ hT ho hx hAp hRp hXp hnext
    (certifiedPlaneAnswers_small table unit B hB v₀ hn.un_succ hT ho (hx.mk hXp) hAp.rat_natCast) reply

end SubexponentialFiltration
