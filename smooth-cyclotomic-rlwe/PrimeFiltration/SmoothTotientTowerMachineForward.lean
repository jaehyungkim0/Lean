import PrimeFiltration.SmoothTotientTowerMachineStage
import PrimeFiltration.SmoothTotientPlaneForwardCost

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Module NumberField OneField
open scoped ENNReal

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

theorem packMachinePlane_correct (x : SmoothTowerOrigin) (j : ℕ) (level : j ≤ Nat.log 2 x.conductor)
    (q : SmoothPlaneQuery x.conductor x.cap (x.index j+1)) (a : WrittenPlaneReply (x.index j+1)) :
    SmoothTowerMachineQuery.correct (packMachinePlane x j (x.index j+1) (x.index_succ j) level q) a ↔
      smoothPlaneCorrect (x.rationalBasis j) q a := by
  let w := packMachinePlane x j (x.index j+1) (x.index_succ j) level q
  have eq : w.origin = x := packMachinePlane_origin x j _ (x.index_succ j) level q
  have aux (y : SmoothTowerOrigin) (e : y = x)
      (h : y.index j+1 = x.index j+1)
      (r : SmoothPlaneQuery y.conductor y.cap (x.index j+1))
      (v : r.1 = q.1) :
      smoothPlaneCorrect ((y.rationalBasis j).reindex (finCongr h)) r a ↔
        smoothPlaneCorrect (x.rationalBasis j) q a := by
    subst y
    have eq : r = q := Subtype.ext v
    subst r
    rw [finCongr_refl, Basis.reindex_refl]
  exact aux w.origin eq w.index w.read rfl

/-- Replace a local request by the same request on the encoded recursion
interface. The numerical reply type is preserved. -/
noncomputable def smoothTowerMachineForward (x : SmoothTowerOrigin) (j : ℕ) (level : j ≤ Nat.log 2 x.conductor)
    (q : (SamplingAndCoins ⊞ smoothPlaneSig x.conductor x.cap (x.index j+1)).Query) :
    Alg (SamplingAndCoins ⊞ smoothTowerMachineSig j)
      ((SamplingAndCoins ⊞ smoothPlaneSig x.conductor x.cap (x.index j+1)).Answer q) :=
  match q with
  | .inl a => Alg.ask (S := SamplingAndCoins ⊞ smoothTowerMachineSig j) (.inl a)
  | .inr a => Alg.ask (S := SamplingAndCoins ⊞ smoothTowerMachineSig j)
      (.inr (packMachinePlane x j _ (x.index_succ j) level a))

theorem smoothTowerMachineForward_sure (cs : ℕ) (x : SmoothTowerOrigin) (j : ℕ)
    (level : j ≤ Nat.log 2 x.conductor) (q : (SamplingAndCoins ⊞ smoothPlaneSig x.conductor x.cap (x.index j+1)).Query) :
    (smoothTowerMachineForward x j level q).Sure ((baseAns cs).add SmoothTowerMachineQuery.correct)
      (((baseAns cs).add (smoothPlaneCorrect (x.rationalBasis j))) q) := by
  cases q with
  | inl a => exact Alg.Sure.ask fun _ h => h
  | inr a => exact Alg.Sure.ask fun b h => (packMachinePlane_correct x j level a b).1 h

omit [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] in
theorem smoothTowerMachineForward_event (x : SmoothTowerOrigin) (j : ℕ)
    (level : j ≤ Nat.log 2 x.conductor) (q : (SamplingAndCoins ⊞ smoothPlaneSig x.conductor x.cap (x.index j+1)).Query) :
    (smoothTowerMachineForward x j level q).Event := by
  cases q <;> trivial

theorem smoothTowerMachineForward_feas {Γ : Ctx} {x : Γ.ι → SmoothTowerOrigin} {j : Γ.ι → ℕ}
    (cs power : ℕ) (level : ∀ i, j i ≤ Nat.log 2 (x i).conductor)
    (hp : PolyU Γ fun i => (x i).conductor) (hg : Poly Γ fun i => (x i).exponents)
    (hn : PolyU Γ fun i => (x i).index (j i)+1) (hj : Poly Γ j)
    (size : ∀ i (q : SmoothPlaneQuery (x i).conductor (x i).cap ((x i).index (j i)+1)) a,
      smoothPlaneCorrect ((x i).rationalBasis (j i)) q a →
      writtenPlaneAnswers ((x i).index (j i)+1) power (writtenImprovementPlaneQuery q.1.1 q.1.2) a) :
    Feas (Γ.query (fun i => SamplingAndCoins ⊞ smoothPlaneSig (x i).conductor (x i).cap ((x i).index (j i)+1))
      (fun _ _ => True))
      (fun i => (baseAns cs).add (SmoothTowerMachineQuery.correct (j := j i.1))) fun i =>
        smoothTowerMachineForward (x i.1) (j i.1) (level i.1) i.2.1 := by
  let stage i := smoothPlaneSig (x i).conductor (x i).cap ((x i).index (j i)+1)
  refine Feas.query_add (Γ := Γ) (S := fun _ => SamplingAndCoins) (S' := stage)
    (T := fun i => SamplingAndCoins ⊞ smoothTowerMachineSig (j i))
    (P := fun _ _ => True) (ans := fun i => (baseAns cs).add (SmoothTowerMachineQuery.correct (j := j i)))
    (h := fun i => smoothTowerMachineForward (x i) (j i) (level i)) ?_ ?_
  · let Δ := Γ.query (fun _ => SamplingAndCoins) (fun _ _ => True)
    let q (i : Δ.ι) := i.2.1
    have hq : PolyT Δ fun i => InterfaceCode.q (q i) := Poly.query
    obtain ⟨B,hB,le⟩ := exists_answers cs hq.2
    have small : QL.Small Δ (fun i => SamplingAndCoins.Answer (q i)) (fun i => baseAns cs (q i)) :=
      QL.Small.of_le hB fun i a h => le i _ le_rfl a h
    exact Feas.ask ((PolyT.const _).cons hq) small
  · let Δ := Γ.query stage (fun _ _ => True)
    let q (i : Δ.ι) := i.2.1
    let r (i : Δ.ι) := packMachinePlane (x i.1) (j i.1) _ ((x i.1).index_succ (j i.1)) (level i.1) (q i)
    have hq : Poly Δ fun i => (q i).1 := by exact Poly.query
    have data : Poly Δ fun i => (r i).1 := writeMachinePlane_poly hp.weaken hg.weaken hj.weaken hn.toPoly.weaken hq
    have pack := writtenImprovementPlaneQuery_poly hq.fst hq.snd
    have small : QL.Small Δ (fun i => WrittenPlaneReply ((x i.1).index (j i.1)+1))
        (fun i a => SmoothTowerMachineQuery.correct (r i) a) :=
      QL.Small.of_le (((PBd.const 1).add pack.leafCount).pow power) fun i a h =>
        size i.1 (q i) a ((packMachinePlane_correct _ _ (level i.1) (q i) a).1 h)
    exact Feas.ask ((PolyT.const _).cons data) small


set_option maxHeartbeats 1600000 in
theorem smoothTowerMachineForward_events (cs : ℕ) (x : SmoothTowerOrigin) (j : ℕ)
    (level : j ≤ Nat.log 2 x.conductor) {A : Type}
    (code : Alg (SamplingAndCoins ⊞ smoothPlaneSig x.conductor x.cap (x.index j+1)) A) :
    (code.subst (smoothTowerMachineForward x j level)).events
      ((QL.gaussian cs).add (SmoothTowerMachineQuery.correct (j := j))).laws ≤
      code.events ((QL.gaussian cs).add
        (smoothPlaneCorrect (p := x.conductor) (cap := x.cap) (x.rationalBasis j))).laws := by
  let L := ((QL.gaussian cs).add (smoothPlaneCorrect (p := x.conductor) (cap := x.cap) (x.rationalBasis j))).laws
  let M := ((QL.gaussian cs).add (SmoothTowerMachineQuery.correct (j := j))).laws
  simp only [Alg.events, Alg.wp_subst]
  refine Alg.wp_mono_fn (L.good_top 1) le_rfl fun q _ f => ?_
  cases q with
  | inl q =>
    change 1 + (⨆ μ ∈ M (.inl q), ∑' a, μ a * f a) ≤ 1 + (⨆ μ ∈ L (.inl q), ∑' a, μ a * f a)
    exact le_rfl
  | inr q =>
    let r := packMachinePlane x j _ (x.index_succ j) level q
    change 1 + (⨆ μ ∈ M (.inr r), ∑' a, μ a * f a) ≤ 1 + (⨆ μ ∈ L (.inr q), ∑' a, μ a * f a)
    have sub : M (.inr r) ⊆ L (.inr q) := fun _ h a ha => (packMachinePlane_correct x j level q a).1 (h a ha)
    exact add_le_add_right (biSup_mono (f := fun μ => ∑' a, μ a * f a) sub) 1

end PrimeFiltration
