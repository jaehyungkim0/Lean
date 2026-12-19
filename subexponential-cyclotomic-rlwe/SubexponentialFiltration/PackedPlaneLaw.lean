import SubexponentialFiltration.PackedScheduledPlane
import QL.Text.Alg.Cost.Union

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField
open scoped ENNReal

private noncomputable abbrev rawPlane (o : SmoothTowerOrigin) :=
  scheduledPlane o.conductor.totient o.conductor (weakInstanceBlock o) (o.coordinates (weakTowerStage o))
    (o.multiplication (weakTowerStage o)) (o.unit (weakTowerStage o))

private noncomputable def rawHandler (o : SmoothTowerOrigin) :
    (r : (PlaneBodySig (weakTowerDegree o)).Query) →
      Alg SamplingAndCoins ((PlaneBodySig (weakTowerDegree o)).Answer r)
  | .inl r => Alg.ask r
  | .inr r => rawPlane o r

private noncomputable def packedHandler (o : SmoothTowerOrigin) :
    (r : (PlaneBodySig (weakTowerDegree o)).Query) →
      Alg SamplingAndCoins ((PlaneBodySig (weakTowerDegree o)).Answer r)
  | .inl r => Alg.ask r
  | .inr r => Alg.tick.bind fun _ => packedScheduledPlane o r

set_option maxHeartbeats 2200000 in
theorem answerPackedPlane_wp {α : Type} (o : SmoothTowerOrigin)
    (t : Alg (PlaneBodySig (weakTowerDegree o)) α) (L : Laws SamplingAndCoins)
    (valid : ∀ r, (t.Asked (L.ans.add (certifiedPlaneAnswers (o.rationalBasis (weakTowerStage o))
      (o.multiplication (weakTowerStage o)) (weakInstanceQuality o (weakInstanceDepth o))))) (.inr r) →
        ValidGeneralPlane (o.rationalBasis (weakTowerStage o)) r)
    (f : α → ℝ≥0∞) :
    (t.answer (packedScheduledPlane o)).wp (L.fn 0) 0 f =
      (closePlaneBody (rawPlane o) t).wp (L.fn 0) 0 f := by
  let ans := L.ans.add (certifiedPlaneAnswers (o.rationalBasis (weakTowerStage o))
    (o.multiplication (weakTowerStage o)) (weakInstanceQuality o (weakInstanceDepth o)))
  have fold₀ : t.answer (packedScheduledPlane o) = t.subst (packedHandler o) := by
    unfold Alg.answer
    congr 1
    funext r
    cases r <;> rfl
  have fold₁ : closePlaneBody (rawPlane o) t = t.subst (rawHandler o) := by
    unfold closePlaneBody
    congr 1
    funext r
    cases r <;> rfl
  rw [fold₀,fold₁]
  have sure₀ (r) (_ : t.Asked ans r) : (packedHandler o r).Sure L.ans (ans r) := by
    cases r with
    | inl r => exact .ask (fun _ h => h)
    | inr r => exact Alg.Sure.tick_bind (packedScheduledPlane_sure o r L.ans)
  have sure₁ (r) (asked : t.Asked ans r) : (rawHandler o r).Sure L.ans (ans r) := by
    cases r with
    | inl r => exact .ask (fun _ h => h)
    | inr r =>
      have v := valid r asked
      change (weakTowerRaw o (weakInstanceDepth o) r).Sure L.ans _
      exact fun a out => weakTowerRaw_certified o (weakInstanceDepth o) r ⟨le_rfl,v⟩ a
        (out.mono fun _ _ _ => trivial)
  have same (r) (asked : t.Asked ans r) (g) :
      (packedHandler o r).wp (L.fn 0) 0 g = (rawHandler o r).wp (L.fn 0) 0 g := by
    cases r with
    | inl r => rfl
    | inr r =>
      change (Alg.tick.bind fun _ => packedScheduledPlane o r).wp (L.fn 0) 0 g = _
      rw [Alg.wp_bind,Alg.wp_tick,zero_add]
      exact packedScheduledPlane_wp o r (valid r asked) L g
  exact le_antisymm (Alg.wp_subst_le_of_asked sure₀ (fun r a g => (same r a g).le) f)
    (Alg.wp_subst_le_of_asked sure₁ (fun r a g => (same r a g).ge) f)

end SubexponentialFiltration
