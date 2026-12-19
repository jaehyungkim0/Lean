import SubexponentialFiltration.ValueProbe
import SubexponentialFiltration.ValueAscentCost
import SubexponentialFiltration.ValueGridCost
import SubexponentialFiltration.WrittenSeedCost
import SubexponentialFiltration.PlaneAnswerSize

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5800000 in
theorem valueProbeBody_feas {Γ : Ctx} {m n J A j₀ : Γ.ι → ℕ}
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
    (hJpos : ∀ i, 1 ≤ J i) (hA : ∀ i, 1 ≤ A i) (dyadic : ∀ i, IsPow2 (A i : ℚ))
    (degree : ∀ i, (U i).lat.deg ≤ 0)
    {X : Γ.ι → ℚ} (hX : ∀ i, 1 ≤ X i)
    (large : ∀ i, 800*(stageCalibration (m i) (n i+1) (J i) (determinantAmplitude (n i+1) (m i)) : ℝ)^5*
      (A i : ℝ)^2 ≤ √(2*(j₀ i : ℝ)))
    (grow : ∀ i j, 2 ≤ j → j ≤ J i →
      ((2*j : ℕ) : ℝ) ≤ binarySchedule (A i)
        (valueRatio (stageCalibration (m i) (n i+1) (J i) (determinantAmplitude (n i+1) (m i)))
          (A i) (n i+1) (j₀ i)) (j-1))
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hJ : PolyU Γ J) (h₀ : Poly Γ j₀)
    (hN : PolyU Γ fun i => ((root i).powerBasis ℚ).dim)
    (hD₀ : Poly Γ D₀) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hAp : Poly Γ A) (hXp : Poly Γ X) :
    Feas Γ (fun i => (baseAns cs).add (certifiedPlaneAnswers (θ i) (T i) (A i))) fun i =>
      valueProbeBody (m i) (J i) (A i) (j₀ i) (D₀ i) (T i) (one i) (x i) (X i) := by
  let ans i := certifiedPlaneAnswers (θ i) (T i) (A i)
  let ok i := (baseAns cs).add (ans i)
  let ask (i : Γ.ι) := Alg.ask (S := PlaneBodySig (n i+1)) (.inr (x i,X i))
  let trial (i : Γ.ι) := (ask i).bind (guardGeneralForm (T i) (x i) (A i) (X i))
  have initial := certifiedPlaneAnswers_small table unit B hB v₀ hn.un_succ hT ho (hx.mk hXp) hAp.rat_natCast
  have hAsk : Feas Γ ok ask := generalPlaneAsk_feas (hx.mk hXp) initial
  have start : Feas Γ ok trial :=
    hAsk.bind (guardGeneralForm_feas hn.un_succ.weaken hT.weaken hx.weaken hAp.rat_natCast.weaken hXp.weaken Poly.var)
  let Δ := Γ.ext (fun i => WrittenPlaneForm (n i+1))
    (fun i H => (Alg.tries 2 (trial i)).Out (ok i) (some H))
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
    have Apos : 0 < A i.1 := Nat.succ_le_iff.mp (hA i.1)
    have scale : (0 : ℚ) < 2*A i.1*X i.1 := by
      have := zero_lt_one.trans_le (hX i.1)
      positivity
    exact writtenPlaneSeed_spec (θ i.1) (U i.1) (x i.1) (enc i.1) (v₀ i.1) i.2.1 _ scale int hi
  have hpSeed : Poly Δ seed := writtenPlaneSeed_poly hn.un_succ.weaken hx.weaken Poly.var
    (((QL.Poly.const (2 : ℚ)).rat_mul hAp.rat_natCast.weaken).rat_mul hXp.weaken)
  obtain ⟨power,reply⟩ := certifiedShear_capacity table unit B hB v₀ hn.un_succ hT ho hAp.rat_natCast
  have room : PBd Γ (fun i => Γ.sz i + 1) := PBd.sz.add (.const 1)
  have raw := valueAscent_feas (Γ := Δ) cs power room.weaken (fun i => root i.1) (fun i => B i.1)
    (fun i => hB i.1) (fun i => cols i.1) (fun i => short i.1) (fun i => table i.1) (fun i => unit i.1)
    (fun i => U i.1) (fun i => enc i.1) (fun i => v₀ i.1) (fun i => hJpos i.1)
    (fun i => hA i.1) (fun i => dyadic i.1) (fun i => degree i.1) (fun i => large i.1) (fun i => hX i.1)
    (fun i => (data i).1) (fun i => grow i.1) (fun i => (data i).2.le) hm.weaken hn.weaken hJ.weaken h₀.weaken
    hN.weaken hD₀.weaken hT.weaken ho.weaken hx.weaken hpSeed hAp.weaken hXp.weaken
  unfold valueProbeBody
  exact (Feas.tries (Poly.un_const 2) start).andThen
    (liftShearCall_feas (Γ := Δ) cs power room.weaken hn.un_succ.weaken hT.weaken ho.weaken
      (readValueTensor_feas hn.un_succ.weaken hJ.weaken raw) (fun i => reply i.1))

end SubexponentialFiltration
