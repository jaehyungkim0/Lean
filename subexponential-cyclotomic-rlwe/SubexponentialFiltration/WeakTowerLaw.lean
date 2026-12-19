import SubexponentialFiltration.WeakTowerProgram
import QL.Text.Alg.Cost.Union

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField
open scoped ENNReal

noncomputable abbrev weakTowerLeaf (o : SmoothTowerOrigin) :=
  classicalPlaneSeed o.conductor (weakInstanceBlock o) 6
    (o.multiplication (weakTowerStage o)) (o.unit (weakTowerStage o)) (weakInstanceQuality o 0)

noncomputable abbrev weakTowerNode (o : SmoothTowerOrigin) :=
  weakPlaneBody o.conductor (gainLastIndex o.conductor.totient weakGainExponent)
    (gainDyadicBase o.conductor.totient^weakGainExponent) (weakInstanceQuality o)
    (o.coordinates (weakTowerStage o)) (o.multiplication (weakTowerStage o)) (o.unit (weakTowerStage o))

noncomputable def weakTowerRaw (o : SmoothTowerOrigin) :=
  closePlaneCalls (weakTowerLeaf o) (weakTowerNode o)

theorem weakTowerRaw_certified (o : SmoothTowerOrigin) (j : ℕ)
    (r : GeneralPlaneRequest (weakTowerDegree o)) (v : WeakTowerData.Valid ⟨o,j,r⟩) :
    (weakTowerRaw o j r).Sure ⊤ (weakTowerCorrect j (⟨⟨o,j,r⟩,v,rfl⟩ : WeakTowerQuery j)) := by
  intro a out H mem
  have e : a = some H := mem
  subst a
  obtain ⟨U,enc,_⟩ := v.2.2
  exact ⟨weakPlaneRun_sound o.conductor (weakInstanceBlock o) _ _ _ _ _ _ j r _ out H (by simp),U,enc⟩

theorem weakTowerRun_sure_for (sample : AllowedAnswers SamplingAndCoins) (j : ℕ) (q : WeakTowerQuery j) :
    (weakTowerProgram.run j q).Sure sample (weakTowerCorrect j q) :=
  weakTowerProgram.sure _ _ (weakTowerBase_sure_for sample) (weakTowerBody_sure_for sample) j q

theorem weakTowerRun_sure (cs : ℕ) (j : ℕ) (q : WeakTowerQuery j) :
    (weakTowerProgram.run j q).Sure (baseAns cs) (weakTowerCorrect j q) :=
  weakTowerProgram.sure _ _ (weakTowerBase_sure cs) (weakTowerBody_sure cs) j q

private noncomputable def rawSubstitution (o : SmoothTowerOrigin) (j : ℕ) :
    (r : (PlaneBodySig (weakTowerDegree o)).Query) →
      Alg SamplingAndCoins ((PlaneBodySig (weakTowerDegree o)).Answer r)
  | .inl r => Alg.ask r
  | .inr r => weakTowerRaw o j r

private theorem weakTowerRaw_step (j : ℕ) (q : WeakTowerQuery (j+1)) :
    weakTowerRaw q.1.1 (j+1) q.1.2.2 =
      (weakTowerLocalBody j q).subst (rawSubstitution q.1.1 j) := by
  unfold weakTowerRaw
  rw [closePlaneCalls]
  congr 1
  funext r
  cases r <;> rfl

noncomputable def weakTowerSubstitution (o : SmoothTowerOrigin) (j : ℕ) :
    (r : (PlaneBodySig (weakTowerDegree o)).Query) →
      Alg SamplingAndCoins ((PlaneBodySig (weakTowerDegree o)).Answer r) :=
  fun r => (weakTowerForward j o r).answer (weakTowerProgram.run j)

theorem weakTowerRun_step (j : ℕ) (q : WeakTowerQuery (j+1)) :
    weakTowerProgram.run (j+1) q = (weakTowerLocalBody j q).subst (weakTowerSubstitution q.1.1 j) := by
  change ((weakTowerLocalBody j q).subst (weakTowerForward j q.1.1)).answer _ = _
  exact Alg.subst_subst _ _ _

set_option maxHeartbeats 1600000 in
theorem weakTowerRun_wp (L : Laws SamplingAndCoins) (j : ℕ) (q : WeakTowerQuery j)
    (f : Option (WrittenPlaneForm (weakTowerDegree q.1.1)) → ℝ≥0∞) :
    (weakTowerProgram.run j q).wp (L.fn 0) 0 f =
      (weakTowerRaw q.1.1 j q.1.2.2).wp (L.fn 0) 0 f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let o := q.1.1
    let ans := L.ans.add (certifiedPlaneAnswers (o.rationalBasis (weakTowerStage o))
      (o.multiplication (weakTowerStage o)) (weakInstanceQuality o j))
    rw [weakTowerRun_step, weakTowerRaw_step]
    change ((weakTowerLocalBody j q).subst (weakTowerSubstitution o j)).wp (L.fn 0) 0 f =
      ((weakTowerLocalBody j q).subst (rawSubstitution o j)).wp (L.fn 0) 0 f
    have forward (r) (asked : (weakTowerLocalBody j q).Asked ans r) :
        (weakTowerSubstitution o j r).Sure L.ans (ans r) := by
      cases r with
      | inl r => exact .ask (fun _ h => h)
      | inr r =>
        have v := weakTowerLocalBody_validChild q asked
        let p : WeakTowerQuery j := ⟨⟨o,j,r⟩,v,rfl⟩
        unfold weakTowerSubstitution
        rw [weakTowerForward_inr j o r v]
        change (Alg.tick.bind fun _ => weakTowerProgram.run j p).Sure L.ans (ans (.inr r))
        exact Alg.Sure.tick_bind (fun a out => weakTowerRun_sure_for L.ans j p a out)
    have backward (r) (asked : (weakTowerLocalBody j q).Asked ans r) :
        (rawSubstitution o j r).Sure L.ans (ans r) := by
      cases r with
      | inl r => exact .ask (fun _ h => h)
      | inr r =>
        have v := weakTowerLocalBody_validChild q asked
        exact fun a out => weakTowerRaw_certified o j r v a (out.mono (fun _ _ _ => trivial))
    have same (r) (asked : (weakTowerLocalBody j q).Asked ans r) (g) :
        (weakTowerSubstitution o j r).wp (L.fn 0) 0 g =
          (rawSubstitution o j r).wp (L.fn 0) 0 g := by
      cases r with
      | inl r => rfl
      | inr r =>
        have v := weakTowerLocalBody_validChild q asked
        let p : WeakTowerQuery j := ⟨⟨o,j,r⟩,v,rfl⟩
        unfold weakTowerSubstitution
        rw [weakTowerForward_inr j o r v]
        change (Alg.tick.bind fun _ => weakTowerProgram.run j p).wp (L.fn 0) 0 g = _
        rw [Alg.wp_bind,Alg.wp_tick,zero_add]
        exact ih p g
    exact le_antisymm (Alg.wp_subst_le_of_asked forward (fun r a g => (same r a g).le) f)
      (Alg.wp_subst_le_of_asked backward (fun r a g => (same r a g).ge) f)

end SubexponentialFiltration
