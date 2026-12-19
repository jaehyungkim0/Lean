import SubexponentialFiltration.PackedLine
import SubexponentialFiltration.PackedValueGuarantee
import SubexponentialFiltration.ChartPacket

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

set_option maxHeartbeats 5400000 in
theorem packedChart_tracking (o : SmoothTowerOrigin) (p a tries depth : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ o.conductor) (ha : a < p) (split : o.conductor ∣ p-1)
    (base : IsPrimitiveRoot (a : ZMod p) o.conductor)
    (U : LatData (o.field (weakTowerStage o)) (Fin 2)) (x : WrittenLattice (weakTowerDegree o) 2)
    (hx : IsEncodingOf (o.rationalBasis (weakTowerStage o)) x U.lat)
    (v₀ : Place (o.field (weakTowerStage o))) (degree : U.lat.deg ≤ 0) (W : U.lat.Saturated)
    (rank : moduleRank W.1 = 1) (large : Real.log 2 ≤ U.lat.metric.degree W.1) :
    let s := weakTowerStage o
    let F := o.field s
    let P := RingHom.ker (baseFieldResidue base o.primitive F.val.toRingHom split)
    let S := writtenChartSystem hp ha base o.primitive (o.basis_product s) (o.basis s) (o.basis_value s)
      F.val.toRingHom split x U hx
    let run := trackResidueLineLoop p (packedChart o p a tries x) depth
    ∃ t, ValidResidueLine p (depth+1) t ∧
      W.1 ≤ Submodule.span (𝓞 F) {chartLift S.frame t} ⊔ P^(depth+1) • U.lat.carrierModule ∧
      run.prob gauss (· ≠ some t) ≤ (((depth+1)*p+1 : ℕ) : ℝ≥0∞)*(1/4)^tries := by
  classical
  intro s F P S run
  let m := o.conductor
  let n := o.index s
  let θ := o.rationalBasis s
  let root := o.primitive
  let B := o.basis s
  let hB := o.basis_value s
  let hT := o.basis_product s
  let one := o.unit s
  let hOne := o.basis_unit s
  let c := writtenAmbientColumns (o.integralCoordinates s)
  let hc := writtenAmbientColumns_spec root B (o.integralCoordinates s) (o.integralCoordinates_spec s)
  let unit := writtenUnitCoordinates (o.multiplication s)
  let hUnit := writtenUnitCoordinates_spec hT B hB
  have prime : p.Prime := Fact.out
  let inst : P.IsMaximal := residueRingHom_maximal (baseFieldResidue base root F.val.toRingHom split)
  obtain ⟨best,valid,follows,correct⟩ := exists_saturatedLine_charts S W rank
  let u := U.lat.metric.degree W.1
  have upos : 0 < u := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le large
  let χ := packedChart o p a tries x
  let val (j : ℕ) (t : ResidueLine) :=
    planeMaximum (Classical.choose (writtenChartAt_spec hp ha split base root B hB c hc
      unit hUnit hT one hOne U x hx (j-1) t))
  have each (j : ℕ) (t : ResidueLine) (ht : ValidResidueLine p (j+1) t) :
      (best j = t → val (j+1) t = u) ∧
      (best j ≠ t → val (j+1) t ≤ max 0 (u - Real.log (p : ℝ)/((n+1 : ℕ) : ℝ))) ∧
      (χ (j+1) t).prob gauss (fun o => ¬ ∃ v ∈ o, CertifiedValue (n+1) (val (j+1) t) v) ≤ (1/4)^tries := by
    have select := Classical.choose_spec (writtenChartAt_spec hp ha split base root B hB c hc
      unit hUnit hT one hOne U x hx j t)
    let L := Classical.choose (writtenChartAt_spec hp ha split base root B hB c hc unit hUnit hT one hOne U x hx j t)
    obtain ⟨full,inj,V,carrier,sub,metric,kill,pull,enc⟩ := select
    have modDeg : L.deg ≤ 0 := by
      change L.metric.degree L.carrierModule ≤ 0
      rw [metric]
      exact (U.lat.metric.deg_le_of_rk_eq U.lat.finitelyGenerated sub (L.rk_fin.trans U.lat.rk_fin.symm)).trans degree
    have dV : V.lat.deg ≤ 0 := by rw [pull,planeDegree_pull]; exact modDeg
    have valEq : val (j+1) t = planeMaximum V.lat := by
      rw [pull,planeMaximum_pull]
    have sep := chartDegreeGap U.lat L sub metric degree W rank upos prime kill
    have dec := packedValue_spec o _ V enc dV v₀
    have dim : finrank ℚ (o.field (weakTowerStage o)) = n+1 := (finrank_eq_card_basis θ).trans (Fintype.card_fin _)
    refine ⟨fun eq => ?_,fun ne => ?_,?_⟩
    · rw [valEq,pull,planeMaximum_pull]
      apply sep.1
      rw [carrier]
      exact (correct j t ht).mpr eq
    · rw [valEq,pull,planeMaximum_pull]
      have lose : ¬ W.1 ≤ L.carrierModule := by
        rw [carrier]
        exact fun keep => ne ((correct j t ht).mp keep)
      simpa only [dim] using sep.2 lose
    · rw [valEq]
      let bad := fun (out : Option ℚ) => ¬ ∃ v ∈ out, CertifiedValue (n+1) (planeMaximum V.lat) v
      let weight := fun a => @ite ℝ≥0∞ (bad a) (Classical.propDecidable _) 1 0
      have law := amplifyValueLoop_wp (packedValue o (packedChartLattice o p a x (j+1) t)) gauss tries weight
      have bounded := (amplifyValue_spec dec.1 dec.2 tries).2
      have same : packedChartLattice o p a x (j+1) t =
          (writtenChartAt m p a j c unit (o.multiplication s) one x t).2 := by
        unfold packedChartLattice
        rw [Nat.add_sub_cancel]
      refine law.le.trans ?_
      rw [same]
      exact bounded
  refine ⟨best depth,valid _,(correct depth _ (valid _)).mpr rfl,?_⟩
  let weight := fun a => @ite ℝ≥0∞ (a ≠ some (best depth)) (Classical.propDecidable _) 1 0
  have law := trackResidueLineLoop_wp p χ depth gauss weight
  refine law.le.trans ?_
  exact trackResidueLine_probability (n := n+1) gauss prime.one_lt χ val best depth
    (fun j _ => valid j) (fun j _ => follows j)
    (fun j _ t ht ne => by
      rw [(each j (best j) (valid j)).1 rfl]
      exact residue_score_gap prime.one_lt (Nat.succ_pos n) large ((each j t ht).2.1 (Ne.symm ne)))
    (fun j _ t ht => (each j t ht).2.2)

set_option maxHeartbeats 3500000 in
theorem packedWrittenCharts_probability (o : SmoothTowerOrigin) (p tries depth : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ o.conductor) (split : o.conductor ∣ p-1)
    (U : LatData (o.field (weakTowerStage o)) (Fin 2)) (x : WrittenLattice (weakTowerDegree o) 2)
    (hx : IsEncodingOf (o.rationalBasis (weakTowerStage o)) x U.lat)
    (v₀ : Place (o.field (weakTowerStage o))) (degree : U.lat.deg ≤ 0) (W : U.lat.Saturated)
    (rank : moduleRank W.1 = 1) (large : Real.log 2 ≤ U.lat.metric.degree W.1) :
    let s := weakTowerStage o
    let F := o.field s
    let good (a : ℕ) (t : ResidueLine) := ∃ (ha : a < p) (base : IsPrimitiveRoot (a : ZMod p) o.conductor),
      let P := RingHom.ker (baseFieldResidue base o.primitive F.val.toRingHom split)
      let S := writtenChartSystem hp ha base o.primitive (o.basis_product s) (o.basis s) (o.basis_value s)
        F.val.toRingHom split x U hx
      ValidResidueLine p (depth+1) t ∧
      Submodule.span (𝓞 F) {chartLift S.frame t} ⊔ P^(depth+1) • U.lat.carrierModule =
        W.1 ⊔ P^(depth+1) • U.lat.carrierModule
    (packedWrittenCharts o p tries depth x).prob gauss
      (fun r => ¬ ∃ l ∈ r, List.Forall₂ good (splitRootList o.conductor p) l) ≤
      ((o.conductor.totient : ℝ≥0∞) * (((depth+1)*p+1 : ℕ) : ℝ≥0∞))*(1/4)^tries := by
  intro s F good
  unfold packedWrittenCharts
  rw [mul_assoc,← splitRootList_length split]
  apply events_mapTry_good gauss _ _ good
  intro a ha
  obtain ⟨range,base⟩ := mem_splitRootList.mp ha
  obtain ⟨t,valid,le,budget⟩ := packedChart_tracking o p a tries depth hp range split base U x hx v₀ degree W rank large
  refine (Alg.prob_mono (ans := gauss.ans) ?_).trans budget
  intro out _ bad eq
  let maximal : (RingHom.ker (baseFieldResidue base o.primitive F.val.toRingHom split)).IsMaximal :=
    residueRingHom_maximal (baseFieldResidue base o.primitive F.val.toRingHom split)
  exact bad ⟨t,eq,range,base,valid,saturatedChart_eq _ W rank depth t valid le⟩

end SubexponentialFiltration
