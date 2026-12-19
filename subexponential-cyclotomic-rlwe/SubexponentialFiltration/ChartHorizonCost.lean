import SubexponentialFiltration.ChartRecodeCost
import SubexponentialFiltration.ResidueRootList

namespace SubexponentialFiltration

open QL QL.P01 Matrix Module NumberField PrimeFiltration OneField

set_option maxHeartbeats 3300000 in
theorem writtenChartHorizon_bound {Γ : Ctx} {m p depth n : Γ.ι → ℕ}
    [∀ i, NeZero (m i)] [∀ i, Fact (p i).Prime]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hT : Poly Γ T) (table : ∀ i, IsMultiplicationTable (θ i) (T i))
    (embed : ∀ i, F i →+* K i) (root : ∀ i, IsPrimitiveRoot (ζ i) (m i)) (coprime : ∀ i, ¬p i ∣ m i)
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i z, (B i z : F i) = θ i z)
    {unit : ∀ i, Fin (n i) → ℤ} (hu : Poly Γ unit) (hUnit : ∀ i, unit i = (B i).equivFun 1)
    {c : ∀ i, Fin (n i) → List ℤ} (hc : Poly Γ c)
    (expands : ∀ i z, RingOfIntegers.mapRingHom (embed i) (B i z) =
      ∑ t ∈ Finset.range (c i z).length, ((c i z).getD t 0 : 𝓞 (K i)) * (root i).toInteger^t)
    {one : ∀ i, Fin (n i) → ℚ} (hone : Poly Γ one)
    {x : ∀ i, WrittenLattice (n i) 2} (hx : Poly Γ x)
    {U : ∀ i, LatData (F i) (Fin 2)} (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    (hm : Poly Γ m) (hp : PolyU Γ p) (hd : PolyU Γ depth) (hn : PolyU Γ n) :
    ∃ H, PBd Γ H ∧ ∀ i a, a ∈ splitRootList (m i) (p i) → ∀ e ≤ depth i+1, ∀ t, ValidResidueLine (p i) e t →
      valueHorizon (T i) (writtenChartAt (m i) (p i) a (e-1) (c i) (unit i) (T i) (one i) (x i) t).2 ≤ H i := by
  let : ∀ i, NeZero (p i) := fun i => ⟨(Fact.out : (p i).Prime).ne_zero⟩
  let I (i : Γ.ι) (s : ℕ × ℕ × ResidueLine) :=
    s.1 ∈ splitRootList (m i) (p i) ∧ s.2.1 ≤ depth i+1 ∧ ValidResidueLine (p i) s.2.1 s.2.2
  let Δ := Γ.ext (fun _ => ℕ × ℕ × ResidueLine) I
  have s : Poly Δ fun i => i.2.1 := Poly.var
  have ord : PolyU Δ (fun i => i.2.1.2.1-1) :=
    (PolyU.of_bd s.snd.fst (hd.un_succ.bd.weaken.of_le fun (i : Δ.ι) => i.2.2.2.1)).un_sub (Poly.un_const 1)
  have valid (i : Δ.ι) : i.2.1.1 < p i.1 ∧ IsPrimitiveRoot (i.2.1.1 : ZMod (p i.1)) (m i.1) :=
    mem_splitRootList.mp i.2.2.1
  let : ∀ i : Δ.ι, Field (K i.1) := fun _ => inferInstance
  let : ∀ i : Δ.ι, NumberField (K i.1) := fun _ => inferInstance
  let : ∀ i : Δ.ι, IsCyclotomicExtension {m i.1} ℚ (K i.1) := fun _ => inferInstance
  let : ∀ i : Δ.ι, Field (F i.1) := fun _ => inferInstance
  let : ∀ i : Δ.ι, NumberField (F i.1) := fun _ => inferInstance
  have chart := writtenChartAt_poly (Γ := Δ) hT.weaken (fun i => table i.1) (fun i => embed i.1)
    (fun i => root i.1) (fun i => coprime i.1) (fun i => (valid i).1) (fun i => (valid i).2)
    (fun i => B i.1) (fun i => hB i.1) hu.weaken (fun i => hUnit i.1) hc.weaken (fun i => expands i.1)
    hone.weaken hx.weaken (U := fun i => U i.1) (fun i => enc i.1) s.snd.snd
    hm.weaken hp.weaken s.fst ord hn.weaken
  have P := hp.toPoly.nat_pow hd.un_succ
  have smallBool : Small Γ (fun _ => Bool) (fun _ _ => True) := by
    refine ⟨_,(QL.Poly.const false).leafCount.max (QL.Poly.const true).leafCount,?_⟩
    rintro _ (_ | _) _; exacts [le_max_left _ _,le_max_right _ _]
  have small : Small Γ (fun _ => ℕ × ℕ × ResidueLine) I := by
    refine ((Small.nat_le hp.toPoly).prod ((Small.nat_le (hd.un_succ : PolyU Γ (fun i => depth i+1)).toPoly).prod
      (smallBool.prod (Small.nat_le P)))).mono ?_
    intro i s h
    exact ⟨(mem_splitRootList.mp h.1).1.le,h.2.1,trivial,
      h.2.2.1.le.trans (Nat.pow_le_pow_right ((Fact.out : (p i).Prime).pos) h.2.1)⟩
  have bound := (valueHorizon_poly hn.weaken hT.weaken chart.snd).bd.of_ext small
  obtain ⟨H,bounded,le⟩ := bound
  exact ⟨H,bounded,fun i a ha e he t ht => le i (a,e,t) ⟨ha,he,ht⟩⟩

end SubexponentialFiltration
