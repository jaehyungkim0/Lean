import SubexponentialFiltration.PackedChartGuarantee
import SubexponentialFiltration.PlanePromiseRemoval

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField NumberField Matrix Module
open scoped ENNReal

theorem packedLine_sound (o : SmoothTowerOrigin) (p : ℕ) [Fact p.Prime]
    (w : WrittenShearQuery (weakTowerDegree o)) :
    (packedLine o p w).Sure ⊤ (fun out => ∀ z ∈ out,
      tablePlaneLineAccept (o.multiplication (weakTowerStage o)) (o.unit (weakTowerStage o)) w z) := by
  intro output trace
  obtain ⟨packet,_,last⟩ := trace
  have eq := Alg.out_step.1 last
  subst output
  intro z h
  obtain ⟨charts,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rows,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact checkedLineFromRows_sound _ _ _ _ _ h

private theorem intersectWrittenCharts_le_parent {n : ℕ} (m p j : ℕ)
    (c : Fin n → List ℤ) (unit : Fin n → ℤ) (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 2) (charts : List ResidueLine) :
    intersectWrittenCharts m p j c unit T x charts ≤ writtenLatticeCarrier x := by
  unfold intersectWrittenCharts
  generalize writtenLatticeCarrier x = Y
  generalize (splitRootList m p).zip charts = l
  induction l generalizing Y with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.foldl_cons]
    exact (ih _).trans inf_le_left

set_option maxHeartbeats 4800000 in
theorem packedLine_probability (o : SmoothTowerOrigin) (p : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ o.conductor) (split : o.conductor ∣ p-1)
    (v₀ : Place (o.field (weakTowerStage o))) (w : WrittenShearQuery (weakTowerDegree o))
    (valid : ValidShear w) (aspect : 1 ≤ w.1)
    (strict : (decodeShear (o.rationalBasis (weakTowerStage o)) w valid).kappa + Real.log 2 <
      planeMaximum (decodeShear (o.rationalBasis (weakTowerStage o)) w valid).lat) :
    (packedLine o p w).prob gauss (· = none) ≤ 1/8 := by
  classical
  let s := weakTowerStage o
  let m := o.conductor
  let θ := o.rationalBasis s
  let B := o.basis s
  let one := o.unit s
  let T := o.multiplication s
  let hT := o.basis_product s
  let hOne := o.basis_unit s
  let hB := o.basis_value s
  let c := writtenAmbientColumns (o.integralCoordinates s)
  let hc := writtenAmbientColumns_spec o.primitive B (o.integralCoordinates s) (o.integralCoordinates_spec s)
  let unit := writtenUnitCoordinates T
  let hUnit := writtenUnitCoordinates_spec hT B hB
  let q := decodeShear θ w valid
  let x := tableWrittenFreePlane T one w
  let j := reconstructionDepth (writtenMinorHeight m T x)
  let trials := chartRetryCount m p j
  have enc : IsEncodingOf θ x q.data.lat := decodeShear_freePlane hT B hB one hOne w valid
  have deg : q.data.lat.deg ≤ 0 := (deg_plane q.r_pos q.t).le
  have k0 : 0 ≤ q.kappa := div_nonneg (Real.log_nonneg (by exact_mod_cast valid.2.2)) (by norm_num)
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pos : 0 < planeMaximum q.lat := by linarith only [strict,k0,l0]
  obtain ⟨W,rank,eq⟩ := planeMaximum_attains_positive q.lat deg pos
  have large : Real.log 2 ≤ q.lat.metric.degree W.1 := by linarith only [strict,eq,k0]
  have above : q.kappa < q.lat.metric.degree W.1 := by linarith only [strict,eq,l0]
  have bound := packedWrittenCharts_probability o p trials j hp split q.data x enc v₀ deg W rank large
  unfold packedLine
  rw [Alg.prob_bind_step]
  refine (Alg.prob_mono (ans := gauss.ans) ?_).trans (bound.trans (chartRetryCount_budget m p j))
  intro packet _ bad
  rintro ⟨charts,rfl,good⟩
  let Y := intersectWrittenCharts m p j c unit T x charts
  have sub : Y ≤ writtenLatticeCarrier x := intersectWrittenCharts_le_parent m p j c unit T x charts
  have pre := intersectWrittenCharts_spec hp split o.primitive B hB c hc unit hUnit hT q.data x enc W j charts good
  obtain ⟨R,exactRows,space⟩ := recoverWrittenLineRows_spec (m := m) (p := p)
    hT q.lat x enc W rank (eq ▸ pos.le) Y sub pre
  have accepts := checkedLineFromRows_complete hT one hOne B hB w valid aspect x R W rank above space
  have neq := Option.isSome_iff_ne_none.mp accepts
  have bad' : (recoverWrittenLineRows m p T x Y >>= checkedLineFromRows T one w x) = none := bad
  rw [exactRows] at bad'
  exact neq bad'


end SubexponentialFiltration
