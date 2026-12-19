import SubexponentialFiltration.PackedValue
import SubexponentialFiltration.FullEventMultiplier

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

set_option maxHeartbeats 6200000 in
theorem packedValue_spec (o : SmoothTowerOrigin) (x : WrittenLattice (weakTowerDegree o) 2)
    (U : LatData (o.field (weakTowerStage o)) (Fin 2))
    (enc : IsEncodingOf (o.rationalBasis (weakTowerStage o)) x U.lat)
    (degree : U.lat.deg ≤ 0) (v₀ : Place (o.field (weakTowerStage o))) :
    let u := planeMaximum U.lat
    (packedValue o x).Sure gauss.ans (fun out => ∀ a ∈ out, 0 < a ∧ u ≤ Real.log (a : ℝ)/2) ∧
      (packedValue o x).prob gauss (fun out => ¬ ∃ a ∈ out, CertifiedValue (weakTowerDegree o) u a) ≤ 1/4 := by
  let s := weakTowerStage o
  let m := o.conductor
  let n := weakTowerDegree o
  let N := m.totient
  let k := weakInstanceBlock o
  let root := o.primitive
  let B := o.basis s
  let θ := o.rationalBasis s
  let T := o.multiplication s
  let D := o.coordinates s
  let one := o.unit s
  let A := weakInstanceQuality o (weakInstanceDepth o)
  let J := valueLastIndex N valueDegreeExponent
  let j₀ := valueSwitchIndex N valueDegreeExponent
  obtain ⟨hN,hn,hm⟩ := weakTowerOrigin_arithmetic o
  have nn : 0 < n := Nat.succ_pos _
  have hA : 1 ≤ A := by unfold A weakInstanceQuality weakQualityAt; exact Nat.one_le_two_pow
  have dyadic : IsPow2 (A : ℚ) := weakQualityAt_pow _ _ _ _ _
  obtain ⟨h₀,upper,_,grow,fast,head⟩ := (Classical.choose_spec uniformValue_parameters).2
    (A := A) hN nn hn (NeZero.pos m) hm hA (scheduledPlaneFactor_bound hN)
  have short (v : Place (o.field s)) a : |v (B a : o.field s)| ≤ m :=
    (o.basis_value s a).symm ▸ o.basis_short s v a
  let call := scheduledPlane N m k D T one
  let trial (X : ℚ) := (packedValueBody o x X).answer (packedScheduledPlane o)
  obtain ⟨u0,_,valueUpper⟩ := planeMaximum_spec U.lat degree
  have horizon := valueHorizon_correct (o.basis_product s) B (o.basis_value s) x U enc v₀ nn degree
  have probe (X : ℚ) (hX : 1 ≤ X) :
      (trial X).Sure ⊤ (fun out => ∀ _ ∈ out, planeMaximum U.lat ≤ Real.log (X : ℝ)/2+1/(128*(n : ℝ))) ∧
        (planeMaximum U.lat ≤ Real.log (X : ℝ)/2 → (trial X).prob gauss (· = none) ≤ 1/4) := by
    have raw := valueProbeBody_spec root B (o.basis_value s) D (o.basis_coordinates s) short
      (o.basis_product s) one (o.basis_unit s) U x enc v₀ (h₀.trans upper) h₀ upper hA dyadic degree hX
      (writtenParentRows_span x enc) (fun _ => ∅) (fun _ _ _ _ h => h.elim) grow fast head
    have sound : (trial X).Sure ⊤ (fun out => ∀ _ ∈ out, ∀ W : U.lat.Saturated, moduleRank W.1 = 1 →
        U.lat.metric.degree W.1 ≤ Real.log (X : ℝ)/2+1/(128*(n : ℝ))) := by
      unfold trial Alg.answer
      exact Alg.Sure.subst (fun _ _ _ => trivial) raw.1
    refine ⟨sound.mono (fun _ h a ha => valueUpper _ ?_ (h a ha)), fun le => ?_⟩
    · have xl : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
      positivity
    have old := closedValueProbe_spec root B (o.basis_value s) D (o.basis_coordinates s) short
      (o.basis_product s) one (o.basis_unit s) U x enc v₀ (h₀.trans upper) h₀ upper hA dyadic degree call
      (fun q a trace => scheduledPlane_sound N m k D T one q a (trace.mono (fun _ _ _ => trivial)))
      (fun W y hy Y hy' deg prom => scheduledPlane_probability (k := k) hN hn hm root B (o.basis_value s)
        D (o.basis_coordinates s) short (o.basis_product s) one (o.basis_unit s) v₀ W y hy hy' deg prom)
      (scheduledPlane_events N m k D T one) grow fast head X hX
    have hEq := answerPackedPlane_wp o (packedValueBody o x X) gauss
      (fun r asked => packedValueBody_valid o (x,X) ⟨hX,U,enc,degree⟩ _ (.inr r) asked)
    change (trial X).wp (gauss.fn 0) 0 _ ≤ _
    rw [show (trial X).wp (gauss.fn 0) 0 _ =
      (closedValueProbe m J A j₀ D T one x X call).wp (gauss.fn 0) 0 _ from hEq _]
    exact old.2 le
  unfold packedValue
  exact planeValueGrid_spec (L := gauss) nn u0 horizon trial (ε := 1/4)
    (fun j _ a out => (probe (valueGrid n j) (valueGrid_one n j)).1 _ (out.mono (fun _ _ _ => trivial)) a rfl)
    (fun j _ le => (probe (valueGrid n j) (valueGrid_one n j)).2 le)

end SubexponentialFiltration
