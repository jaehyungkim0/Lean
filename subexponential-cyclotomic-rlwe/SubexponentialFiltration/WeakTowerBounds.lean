import SubexponentialFiltration.WeakTowerLaw

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField
open scoped ENNReal

theorem weakTowerSubstitution_child (cs j : ℕ) (q : WeakTowerQuery (j+1)) :
    (weakTowerBody j q).Asks ((baseAns cs).add (weakTowerCorrect j))
      (Sum.elim ⊤ (fun r => ∃ eq : r.1.1 = q.1.1,
        WeakPlaneChild q.1.1.conductor (gainLastIndex q.1.1.conductor.totient weakGainExponent)
          (weakInstanceQuality q.1.1 j) (q.1.1.multiplication (weakTowerStage q.1.1))
          (q.1.1.unit (weakTowerStage q.1.1)) q.1.2.2
          (cast (congrArg (fun o => GeneralPlaneRequest (weakTowerDegree o)) eq) r.1.2.2))) := by
  unfold weakTowerBody
  refine Alg.Asks.subst_asked
    (fun r _ => weakTowerForward_sure cs j q.1.1 r) ?_
  intro r asked
  cases r with
  | inl r => exact .ask trivial
  | inr r =>
    have v := weakTowerLocalBody_validChild q asked
    have child := weakTowerLocalBody_child q _ (.inr r) asked
    rw [weakTowerForward_inr j q.1.1 r v]
    exact Alg.Asks.ask ⟨rfl,child⟩

theorem weakTowerRun_events (j : ℕ) (q : WeakTowerQuery j) :
    (weakTowerProgram.run j q).events (.on ⊤) ≤
      (((3*splitProductEvents (weakTowerDegree q.1.1) q.1.1.conductor 6+2)*
        (2*planeBodyEvents (weakTowerDegree q.1.1) q.1.1.conductor
          (gainLastIndex q.1.1.conductor.totient weakGainExponent)+2)^j : ℕ) : ℝ≥0∞) := by
  induction j with
  | zero =>
    change (weakTowerLeaf q.1.1 q.1.2.2).events (.on ⊤) ≤ _
    exact (classicalPlaneSeed_events _ _ 6 _ _ _ _).trans (Nat.cast_le.2 (by simp))
  | succ j ih =>
    let o := q.1.1
    let n := weakTowerDegree o
    let m := o.conductor
    let J := gainLastIndex m.totient weakGainExponent
    let E := planeBodyEvents n m J
    let rN := (3*splitProductEvents n m 6+2)*(2*E+2)^j
    let r : ℝ≥0∞ := rN
    have r2 : 2 ≤ r := by
      have hp : 0 < (2*E+2)^j := by positivity
      rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by norm_num]
      exact Nat.cast_le.2 ((Nat.le_add_left 2 (3*splitProductEvents n m 6)).trans
        (Nat.le_mul_of_pos_right _ hp))
    rw [weakTowerRun_step]
    have body := weakPlaneBody_events m J (gainDyadicBase m.totient^weakGainExponent)
      (weakInstanceQuality o) (o.coordinates (weakTowerStage o)) (o.multiplication (weakTowerStage o))
      (o.unit (weakTowerStage o)) j q.1.2.2
    have service (a : (PlaneBodySig n).Query) :
        (weakTowerSubstitution o j a).events (.on ⊤) ≤ 1+r := by
      cases a with
      | inl a => exact (Alg.events_ask _ _).trans le_self_add
      | inr a =>
        by_cases v : WeakTowerData.Valid ⟨o,j,a⟩
        · let p : WeakTowerQuery j := ⟨⟨o,j,a⟩,v,rfl⟩
          unfold weakTowerSubstitution
          rw [weakTowerForward_inr j o a v]
          change (Alg.tick.bind fun _ => weakTowerProgram.run j p).events (.on ⊤) ≤ _
          rw [Alg.events, Alg.wp_bind, Alg.wp_tick]
          exact add_le_add_right (ih p) 1
        · simp [weakTowerSubstitution,weakTowerForward,v,Alg.events,Alg.answer,Alg.subst]
    have bound := Alg.events_subst_le (t := weakTowerLocalBody j q) (h := weakTowerSubstitution o j)
      (ans := ⊤) (ans' := ⊤) (r := 1+r) (fun _ _ _ _ => trivial) (fun a _ => service a)
    change _ ≤ (((3*splitProductEvents n m 6+2)*(2*E+2)^(j+1) : ℕ) : ℝ≥0∞)
    rw [pow_succ,← mul_assoc]
    change _ ≤ ((rN*(2*E+2) : ℕ) : ℝ≥0∞)
    refine bound.trans ((mul_le_mul' le_rfl body).trans ?_)
    calc
      _ = (r+2)*(E : ℝ≥0∞) := by ring
      _ ≤ (r+r)*(E : ℝ≥0∞) := mul_le_mul' (add_le_add_right r2 r) le_rfl
      _ = r*(2*(E : ℝ≥0∞)) := by ring
      _ ≤ r*(2*(E : ℝ≥0∞)+2) := mul_le_mul' le_rfl le_self_add
      _ = _ := by push_cast; rfl

end SubexponentialFiltration
