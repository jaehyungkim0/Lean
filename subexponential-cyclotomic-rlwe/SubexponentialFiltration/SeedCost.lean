import SubexponentialFiltration.SeedSplitCost
import SubexponentialFiltration.GeneralFormCost
import SubexponentialFiltration.PlaneSplitCost
import SubexponentialFiltration.BlockCombinationCost
import PrimeFiltration.SmoothTotientTowerForm

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

/-- The continuation after the deterministic block search. The bound for
this continuation uses the encoded vector, with no block running-time
factor in any of its Gaussian queries. -/
noncomputable def seedFromVector {n : ℕ} (m tries : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (A : ℚ) (req : GeneralPlaneRequest (n+1)) (v : Fin 2 → Fin (n+1) → ℚ) :
    Alg SamplingAndCoins (Option (WrittenPlaneForm (n+1))) :=
  let x := req.1
  let X := req.2
  let R := planeSplit T one x v
  (seedSplitRound m tries T one R.2 (A*X/2)).andThen fun out =>
    guardGeneralForm T x A X (some (tableFormUnpull T R.1 out))

theorem classicalPlaneSeed_eq_fromVector {n : ℕ} (m k tries : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (A : ℚ) (req : GeneralPlaneRequest (n+1)) :
    classicalPlaneSeed m k tries T one A req =
      seedFromVector m tries T one A req (classicalPlaneVector k T (periodParentRows req.1) req.1.2) := rfl

set_option maxHeartbeats 4200000 in
theorem seedFromVector_feas {Γ : Ctx} {p n tries : Γ.ι → ℕ} (cs : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, NeZero (p i)] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    {req : ∀ i, GeneralPlaneRequest (n i+1)} {U : ∀ i, LatData (F i) (Fin 2)}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ))
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) {one : ∀ i, Fin (n i+1) → ℚ}
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (v₀ : ∀ i, Place (F i)) (enc : ∀ i, IsEncodingOf (θ i) (req i).1 (U i).lat)
    {A : Γ.ι → ℚ} {v : ∀ i, Fin 2 → Fin (n i+1) → ℚ}
    (nonzero : ∀ i, (fun j => (θ i).equivFun.symm (v i j)) ≠ 0)
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hReq : Poly Γ req)
    (hT : Poly Γ T) (ho : Poly Γ one) (ht : PolyU Γ tries) (hA : Poly Γ A) (hv : Poly Γ v) :
    Feas Γ (fun _ => baseAns cs) fun i => seedFromVector (p i) (tries i) (T i) (one i) (A i) (req i) (v i) := by
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let R (i : Γ.ι) := planeSplit (T i) (one i) (req i).1 (v i)
  have split (i : Γ.ι) := planeSplit_spec (table i) (B i) (hB i) (one i) (hOne i)
    (req i).1 (U i).lat (enc i) (v i) (nonzero i)
  let U' (i : Γ.ι) := Classical.choose (Classical.choose_spec (split i))
  have hR : Poly Γ R := planeSplit_poly table hOne enc (fun _ => inferInstance) nonzero
    hn.un_succ hT ho hReq.fst hv
  have sigma := (hA.rat_mul hReq.snd).rat_div (QL.Poly.const 2)
  let round (i : Γ.ι) :=
    seedSplitRound (p i) (tries i) (T i) (one i) (R i).2 (A i*(req i).2/2)
  have step : Feas Γ (fun _ => baseAns cs) round :=
    seedSplitRound_feas (U := U') cs hz B hB short table hOne v₀
      (fun i => (Classical.choose_spec (Classical.choose_spec (split i))).2.1) hp hn hR.snd hT ho ht sigma
  unfold seedFromVector
  refine step.andThen ?_
  let Δ := Γ.ext (fun i => WrittenPlaneForm (n i+1)) (fun i H => (round i).Out (baseAns cs) (some H))
  have H : Poly Δ (fun i => i.2.1) := Poly.var
  exact guardGeneralForm_feas hn.un_succ.weaken hT.weaken hReq.fst.weaken hA.weaken hReq.snd.weaken
    (tableFormUnpull_poly hn.un_succ.weaken two.weaken hT.weaken hR.fst.weaken H).some

end SubexponentialFiltration
