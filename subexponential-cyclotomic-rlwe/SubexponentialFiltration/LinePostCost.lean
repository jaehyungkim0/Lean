import SubexponentialFiltration.LineReadoutCost
import SubexponentialFiltration.ChartIntersectionCost

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

set_option maxHeartbeats 3100000 in
/-- The complete deterministic tail of the chart algorithm stays
polynomial even for a packet whose reconstructed line fails the guard. -/
theorem scheduledLinePost_poly {Γ : Ctx} {m p n : Γ.ι → ℕ}
    [∀ i, NeZero (m i)] [∀ i, Fact (p i).Prime]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)}
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {one : ∀ i, Fin (n i+1) → ℚ}
    {c : ∀ i, Fin (n i+1) → List ℤ} {unit : ∀ i, Fin (n i+1) → ℤ}
    {w : ∀ i, WrittenShearQuery (n i+1)} {x : ∀ i, WrittenLattice (n i+1) 2}
    {U : ∀ i, LatData (F i) (Fin 2)} {packet : Γ.ι → Option (List ResidueLine)}
    (coprime : ∀ i, ¬ p i ∣ m i) (split : ∀ i, m i ∣ p i-1) (root : ∀ i, IsPrimitiveRoot (ζ i) (m i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB : ∀ i a, (B i a : F i) = θ i a)
    (coeff : ∀ i a, RingOfIntegers.mapRingHom (F i).val.toRingHom (B i a) =
      ∑ b ∈ Finset.range (c i a).length, ((c i a).getD b 0 : 𝓞 (K i)) * (root i).toInteger^b)
    (hUnit : ∀ i, unit i = (B i).equivFun 1) (table : ∀ i, IsMultiplicationTable (θ i) (T i))
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    (hm : PolyU Γ m) (hp : PolyU Γ p) (hn : PolyU Γ n)
    (hc : Poly Γ c) (hu : Poly Γ unit) (hT : Poly Γ T) (ho : Poly Γ one)
    (hw : Poly Γ w) (hx : Poly Γ x) (hpacket : Poly Γ packet) :
    Poly Γ fun i => (do
      let charts ← packet i
      let depth := reconstructionDepth (writtenMinorHeight (m i) (T i) (x i))
      let Y := intersectWrittenCharts (m i) (p i) depth (c i) (unit i) (T i) (x i) charts
      let rows ← recoverWrittenLineRows (m i) (p i) (T i) (x i) Y
      checkedLineFromRows (T i) (one i) (w i) (x i) rows) := by
  let depth (i : Γ.ι) := reconstructionDepth (writtenMinorHeight (m i) (T i) (x i))
  have hdepth : PolyU Γ depth := reconstructionDepth_poly (writtenMinorHeight_poly hn.un_succ hm.toPoly hT hx)
  let Δ := Γ.ext (fun _ => List ResidueLine) fun i a => packet i = some a
  let C (i : Δ.ι) := i.2.1
  let : ∀ i : Δ.ι, NeZero (m i.1) := fun _ => inferInstance
  let : ∀ i : Δ.ι, Fact ((p i.1).Prime) := fun _ => inferInstance
  let : ∀ i : Δ.ι, NeZero (p i.1) := fun i => ⟨(Fact.out : (p i.1).Prime).ne_zero⟩
  have parents (i : Δ.ι) (a : ℕ) (ha : a ∈ splitRootList (m i.1) (p i.1))
      (t : ResidueLine) (v : Fin 2 → Fin (n i.1+1) → ℚ) (hv : v ∈ writtenLatticeCarrier (x i.1)) :
      (p i.1^(depth i.1+1) : ℕ) • v ∈
        writtenChartPreimage (m i.1) (p i.1) a (depth i.1) (c i.1) (unit i.1) (T i.1) (x i.1) t := by
    obtain ⟨lt,base⟩ := mem_splitRootList.mp ha
    exact writtenChartPreimage_contains (coprime i.1) lt (split i.1) base (root i.1)
      (B i.1) (hB i.1) (c i.1) (coeff i.1) (unit i.1) (hUnit i.1) (table i.1)
      (U i.1) (x i.1) (enc i.1) (depth i.1) t v hv
  let Y (i : Δ.ι) := intersectWrittenCharts (m i.1) (p i.1) (depth i.1) (c i.1) (unit i.1) (T i.1) (x i.1) (C i)
  have hY : Poly Δ Y := intersectWrittenCharts_poly hm.weaken hp.weaken hdepth.weaken hn.un_succ.weaken
    hc.weaken hu.weaken hT.weaken hx.weaken Poly.var (fun i => NeZero.ne (p i.1)) parents
  have recovered := recoverWrittenLineRows_poly hn.weaken hm.toPoly.weaken hp.toPoly.weaken hT.weaken hx.weaken hY
  refine hpacket.option_bind ?_
  refine recovered.option_bind ?_
  exact checkedLineFromRows_poly hn.un_succ.weaken.weaken hn.un_succ.weaken.weaken
    hT.weaken.weaken ho.weaken.weaken hw.weaken.weaken hx.weaken.weaken Poly.var

end SubexponentialFiltration
