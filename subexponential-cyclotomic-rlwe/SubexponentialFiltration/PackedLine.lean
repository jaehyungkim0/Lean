import SubexponentialFiltration.PackedChart
import SubexponentialFiltration.LinePostCost
import SubexponentialFiltration.ScheduledLine

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField Matrix Module NumberField

noncomputable def packedWrittenCharts (o : SmoothTowerOrigin) (p tries depth : ℕ)
    (x : WrittenLattice (weakTowerDegree o) 2) : Alg SamplingAndCoins (Option (List ResidueLine)) :=
  Alg.mapTry (splitRootList o.conductor p) fun a => trackResidueLineLoop p (packedChart o p a tries x) depth

noncomputable def packedLinePost (o : SmoothTowerOrigin) (p : ℕ) [Fact p.Prime]
    (w : WrittenShearQuery (weakTowerDegree o)) (packet : Option (List ResidueLine)) :
    Option (Fin (weakTowerDegree o) → ℚ) :=
  let s := weakTowerStage o
  let T := o.multiplication s
  let one := o.unit s
  let x := tableWrittenFreePlane T one w
  let depth := reconstructionDepth (writtenMinorHeight o.conductor T x)
  let c := writtenAmbientColumns (o.integralCoordinates s)
  let unit := writtenUnitCoordinates T
  do
    let charts ← packet
    let rows ← recoverWrittenLineRows o.conductor p T x (intersectWrittenCharts o.conductor p depth c unit T x charts)
    checkedLineFromRows T one w x rows

noncomputable def packedLine (o : SmoothTowerOrigin) (p : ℕ) [Fact p.Prime]
    (w : WrittenShearQuery (weakTowerDegree o)) : Alg SamplingAndCoins (Option (Fin (weakTowerDegree o) → ℚ)) :=
  let T := o.multiplication (weakTowerStage o)
  let x := tableWrittenFreePlane T (o.unit (weakTowerStage o)) w
  let depth := reconstructionDepth (writtenMinorHeight o.conductor T x)
  (packedWrittenCharts o p (chartRetryCount o.conductor p depth) depth x).bind fun packet =>
    Alg.step [] (packedLinePost o p w packet)

theorem packedWrittenCharts_feas {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {p tries depth : Γ.ι → ℕ} [∀ i, Fact (p i).Prime] {x : ∀ i, WrittenLattice (weakTowerDegree (o i)) 2}
    (cs : ℕ) (origin : Poly Γ o) (written : Poly Γ x)
    (valid : ∀ i, ∃ U : LatData ((o i).field (weakTowerStage (o i))) (Fin 2),
      IsEncodingOf ((o i).rationalBasis (weakTowerStage (o i))) (x i) U.lat ∧ U.lat.deg ≤ 0)
    (block : PBd Γ (fun i => 2^(weakInstanceBlock (o i)+1)))
    (events : PBd Γ (fun i => weakTowerEventBound (o i) (weakInstanceDepth (o i))))
    (pPoly : PolyU Γ p) (dPoly : PolyU Γ depth) (triesPoly : PolyU Γ tries)
    (coprime : ∀ i, ¬ p i ∣ (o i).conductor) (split : ∀ i, (o i).conductor ∣ p i-1) :
    Feas Γ (fun _ => baseAns cs) (fun i => packedWrittenCharts (o i) (p i) (tries i) (depth i) (x i)) := by
  obtain ⟨hm,_,_,_,_,_⟩ := weakTowerOrigin_fields_poly origin
  have roots := splitRootList_poly hm pPoly (fun i => (Fact.out : (p i).Prime).ne_zero)
  let Δ := Γ.ext (fun _ => ℕ) (fun i a => a ∈ splitRootList (o i).conductor (p i))
  let Q (i : Δ.ι) (s : ℕ × ResidueLine) := 1 ≤ s.1 ∧ s.1 ≤ depth i.1+1 ∧ ValidResidueLine (p i.1) s.1 s.2
  let Ξ := Δ.ext (fun _ => ℕ × ResidueLine) Q
  have root i := mem_splitRootList.mp (i : Δ.ι).2.2
  have a : Poly Δ (fun i => i.2.1) := Poly.var
  have inputs : Poly Ξ (fun i => i.2.1) := Poly.var
  have e : PolyU Ξ (fun i => i.2.1.1) := PolyU.of_le inputs.fst dPoly.un_succ.weaken.weaken (fun i => i.2.2.2.1)
  unfold packedWrittenCharts
  refine Feas.mapTry roots (trackResidueLineLoop_feas (Γ := Δ)
    (fun i => (Fact.out : (p i.1).Prime).one_lt) pPoly.weaken dPoly.weaken ?_)
  exact packedChart_feas (Γ := Ξ) cs origin.weaken.weaken written.weaken.weaken
    (fun i => valid i.1.1) block.weaken.weaken events.weaken.weaken pPoly.weaken.weaken a.weaken e
    triesPoly.weaken.weaken inputs.snd (fun i => coprime i.1.1) (fun i => split i.1.1) (fun i => root i.1)

set_option maxHeartbeats 6200000 in
theorem packedLine_feas {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {p : Γ.ι → ℕ} [∀ i, Fact (p i).Prime] {w : ∀ i, WrittenShearQuery (weakTowerDegree (o i))}
    (cs : ℕ) (origin : Poly Γ o) (written : Poly Γ w) (valid : ∀ i, ValidShear (w i))
    (block : PBd Γ (fun i => 2^(weakInstanceBlock (o i)+1)))
    (events : PBd Γ (fun i => weakTowerEventBound (o i) (weakInstanceDepth (o i))))
    (pPoly : PolyU Γ p) (coprime : ∀ i, ¬ p i ∣ (o i).conductor) (split : ∀ i, (o i).conductor ∣ p i-1) :
    Feas Γ (fun _ => baseAns cs) (fun i => packedLine (o i) (p i) (w i)) := by
  let s i := weakTowerStage (o i)
  let m i := (o i).conductor
  let T i := (o i).multiplication (s i)
  let one i := (o i).unit (s i)
  let C i := (o i).integralCoordinates (s i)
  let x i := tableWrittenFreePlane (T i) (one i) (w i)
  let d i := reconstructionDepth (writtenMinorHeight (m i) (T i) (x i))
  let trials i := chartRetryCount (m i) (p i) (d i)
  have ⟨hm,hDim,hn,hD,hT,ho⟩ := weakTowerOrigin_fields_poly origin
  have hC : Poly Γ C := hD.matrix_map (φ := fun _ => Rat.num) Poly.var.rat_num
  have hc := writtenAmbientColumns_poly hDim hn hC
  have hu := writtenUnitCoordinates_poly hn hT
  have hx : Poly Γ x := tableWrittenFreePlane_poly hn hT ho written
  have depth := reconstructionDepth_poly (writtenMinorHeight_poly hn hm.toPoly hT hx)
  have tries : PolyU Γ trials :=
    ((QL.Poly.const 8).nat_mul ((Poly.un_totient hm).toPoly.nat_mul
      (((depth.un_succ.toPoly.nat_mul pPoly.toPoly).nat_add (QL.Poly.const 1))))).un_log2.un_succ
  let q i := decodeShear ((o i).rationalBasis (s i)) (w i) (valid i)
  have enc i := decodeShear_freePlane ((o i).basis_product (s i)) ((o i).basis (s i)) ((o i).basis_value (s i))
    (one i) ((o i).basis_unit (s i)) (w i) (valid i)
  have deg i : (q i).data.lat.deg ≤ 0 := (deg_plane (q i).r_pos (q i).t).le
  have packet := packedWrittenCharts_feas cs origin hx
    (fun i => ⟨(q i).data,enc i,deg i⟩) block events pPoly depth tries coprime split
  unfold packedLine
  refine packet.bind (Feas.step [] ?_)
  let Δ := Γ.ext (fun _ => Option (List ResidueLine))
    (fun i a => (packedWrittenCharts (o i) (p i) (trials i) (d i) (x i)).Out (baseAns cs) a)
  have pred : PolyU Γ (fun i => (o i).index (s i)) :=
    (hn.un_sub (Poly.un_const 1)).congr (fun i => congrArg UnaryNumber.mk (Nat.add_sub_cancel _ _))
  exact scheduledLinePost_poly (Γ := Δ) (fun i => coprime i.1) (fun i => split i.1)
    (fun i => (o i.1).primitive) (fun i => (o i.1).basis (s i.1)) (fun i => (o i.1).basis_value (s i.1))
    (fun i => writtenAmbientColumns_spec (o i.1).primitive ((o i.1).basis (s i.1)) (C i.1)
      ((o i.1).integralCoordinates_spec (s i.1)))
    (fun i => writtenUnitCoordinates_spec ((o i.1).basis_product (s i.1)) ((o i.1).basis (s i.1)) ((o i.1).basis_value (s i.1)))
    (fun i => (o i.1).basis_product (s i.1)) (U := fun i => (q i.1).data) (fun i => enc i.1) hm.weaken pPoly.weaken pred.weaken
    hc.weaken hu.weaken hT.weaken ho.weaken written.weaken hx.weaken Poly.var

end SubexponentialFiltration
