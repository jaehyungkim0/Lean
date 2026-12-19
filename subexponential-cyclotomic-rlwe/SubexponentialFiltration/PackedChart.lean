import SubexponentialFiltration.PackedValue
import SubexponentialFiltration.ValueAmplificationCost
import SubexponentialFiltration.ResidueTrackingCost
import SubexponentialFiltration.ChartHorizonCost
import SubexponentialFiltration.WrittenResidueInput
import SubexponentialFiltration.ScheduledChart

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

noncomputable abbrev packedChartLattice (o : SmoothTowerOrigin) (p a : ℕ)
    (x : WrittenLattice (weakTowerDegree o) 2) (e : ℕ) (t : ResidueLine) :=
  let s := weakTowerStage o
  let T := o.multiplication s
  (writtenChartAt o.conductor p a (e-1) (writtenAmbientColumns (o.integralCoordinates s))
    (writtenUnitCoordinates T) T (o.unit s) x t).2

noncomputable def packedChart (o : SmoothTowerOrigin) (p a tries : ℕ)
    (x : WrittenLattice (weakTowerDegree o) 2) (e : ℕ) (t : ResidueLine) :
    Alg SamplingAndCoins (Option ℚ) :=
  amplifyValueLoop (packedValue o (packedChartLattice o p a x e t)) tries

theorem packedChartLattice_spec (o : SmoothTowerOrigin) (p a e : ℕ) [Fact p.Prime]
    (coprime : ¬ p ∣ o.conductor) (split : o.conductor ∣ p-1)
    (root : a < p ∧ IsPrimitiveRoot (a : ZMod p) o.conductor)
    (x : WrittenLattice (weakTowerDegree o) 2)
    (U : LatData (o.field (weakTowerStage o)) (Fin 2))
    (enc : IsEncodingOf (o.rationalBasis (weakTowerStage o)) x U.lat) (degree : U.lat.deg ≤ 0)
    (t : ResidueLine) :
    ∃ V : LatData (o.field (weakTowerStage o)) (Fin 2),
      IsEncodingOf (o.rationalBasis (weakTowerStage o)) (packedChartLattice o p a x e t) V.lat ∧ V.lat.deg ≤ 0 := by
  let s := weakTowerStage o
  have hc := writtenAmbientColumns_spec o.primitive (o.basis s) (o.integralCoordinates s)
    (o.integralCoordinates_spec s)
  obtain ⟨M', full, inj, V, _, sub, metric, _, pull, encV⟩ :=
    writtenChartAt_spec coprime root.1 split root.2 o.primitive (o.basis s) (o.basis_value s)
      (writtenAmbientColumns (o.integralCoordinates s)) hc (writtenUnitCoordinates (o.multiplication s))
      (writtenUnitCoordinates_spec (o.basis_product s) (o.basis s) (o.basis_value s))
      (o.basis_product s) (o.unit s) (o.basis_unit s) U x enc (e-1) t
  have deg : M'.deg ≤ 0 := by
    change M'.metric.degree M'.carrierModule ≤ 0
    rw [metric]
    exact (U.lat.metric.deg_le_of_rk_eq U.lat.finitelyGenerated sub (M'.rk_fin.trans U.lat.rk_fin.symm)).trans degree
  exact ⟨V,encV, by rw [pull,planeDegree_pull]; exact deg⟩

set_option maxHeartbeats 5500000 in
theorem packedChartLattice_poly {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {p a e : Γ.ι → ℕ} [∀ i, Fact (p i).Prime]
    {x : ∀ i, WrittenLattice (weakTowerDegree (o i)) 2} {t : Γ.ι → ResidueLine}
    (origin : Poly Γ o) (written : Poly Γ x)
    (valid : ∀ i, ∃ U : LatData ((o i).field (weakTowerStage (o i))) (Fin 2),
      IsEncodingOf ((o i).rationalBasis (weakTowerStage (o i))) (x i) U.lat ∧ U.lat.deg ≤ 0)
    (pPoly : PolyU Γ p) (aPoly : Poly Γ a) (ePoly : PolyU Γ e)
    (tPoly : Poly Γ t) (coprime : ∀ i, ¬ p i ∣ (o i).conductor)
    (root : ∀ i, a i < p i ∧ IsPrimitiveRoot (a i : ZMod (p i)) (o i).conductor) :
    Poly Γ (fun i => packedChartLattice (o i) (p i) (a i) (x i) (e i) (t i)) := by
  let s i := weakTowerStage (o i)
  let T i := (o i).multiplication (s i)
  let C i := (o i).integralCoordinates (s i)
  let : ∀ i, NeZero (p i) := fun i => ⟨(Fact.out : (p i).Prime).ne_zero⟩
  have ⟨hm,hDim,hn,hD,hT,hone⟩ := weakTowerOrigin_fields_poly origin
  have hc : Poly Γ C := hD.matrix_map (φ := fun _ => Rat.num) Poly.var.rat_num
  have coeffs := writtenAmbientColumns_poly hDim hn hc
  have units := writtenUnitCoordinates_poly hn hT
  let U i := (valid i).choose
  have chart := writtenChartAt_poly hT (fun i => (o i).basis_product (s i))
    (fun i => ((o i).field (s i)).val.toRingHom) (fun i => (o i).primitive) coprime
    (fun i => (root i).1) (fun i => (root i).2)
    (fun i => (o i).basis (s i)) (fun i => (o i).basis_value (s i)) units
    (fun i => writtenUnitCoordinates_spec ((o i).basis_product (s i)) ((o i).basis (s i)) ((o i).basis_value (s i)))
    coeffs (fun i => writtenAmbientColumns_spec (o i).primitive ((o i).basis (s i)) (C i) ((o i).integralCoordinates_spec (s i)))
    hone written (U := U) (fun i => (valid i).choose_spec.1) tPoly hm.toPoly pPoly aPoly
    (ePoly.un_sub (Poly.un_const 1)) hn
  exact chart.snd

set_option maxHeartbeats 5500000 in
theorem packedChart_feas {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {p a tries e : Γ.ι → ℕ} [∀ i, Fact (p i).Prime]
    {x : ∀ i, WrittenLattice (weakTowerDegree (o i)) 2} {t : Γ.ι → ResidueLine} (cs : ℕ)
    (origin : Poly Γ o) (written : Poly Γ x)
    (valid : ∀ i, ∃ U : LatData ((o i).field (weakTowerStage (o i))) (Fin 2),
      IsEncodingOf ((o i).rationalBasis (weakTowerStage (o i))) (x i) U.lat ∧ U.lat.deg ≤ 0)
    (block : PBd Γ (fun i => 2^(weakInstanceBlock (o i)+1)))
    (events : PBd Γ (fun i => weakTowerEventBound (o i) (weakInstanceDepth (o i))))
    (pPoly : PolyU Γ p) (aPoly : Poly Γ a) (ePoly : PolyU Γ e) (triesPoly : PolyU Γ tries)
    (tPoly : Poly Γ t) (coprime : ∀ i, ¬ p i ∣ (o i).conductor)
    (split : ∀ i, (o i).conductor ∣ p i-1)
    (root : ∀ i, a i < p i ∧ IsPrimitiveRoot (a i : ZMod (p i)) (o i).conductor) :
    Feas Γ (fun _ => baseAns cs) (fun i => packedChart (o i) (p i) (a i) (tries i) (x i) (e i) (t i)) := by
  have chart := packedChartLattice_poly origin written valid pPoly aPoly ePoly tPoly coprime root
  exact amplifyValueLoop_feas triesPoly (packedValue_feas cs origin chart
    (fun i => packedChartLattice_spec (o i) (p i) (a i) (e i) (coprime i) (split i) (root i) (x i) (valid i).choose
      (valid i).choose_spec.1 (valid i).choose_spec.2 (t i)) block events)

end SubexponentialFiltration
