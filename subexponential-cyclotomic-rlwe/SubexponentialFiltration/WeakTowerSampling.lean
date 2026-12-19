import SubexponentialFiltration.WeakTowerClosedAsks
import SubexponentialFiltration.WeakTowerBookkeeping
import SubexponentialFiltration.GuardedPlaneAsks
import SubexponentialFiltration.SeedAsks

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField
open scoped ENNReal

noncomputable def weakTowerDimension (o : SmoothTowerOrigin) :=
  (4*gainLastIndex o.conductor.totient weakGainExponent+1)*weakTowerDegree o

theorem weakTowerBase_onInstance (cs : ℕ) (q : WeakTowerQuery 0) :
    (weakTowerBase q).Asks (baseAns cs) (OnInstance (weakTowerDimension q.1.1)) := by
  let o := q.1.1
  let s := weakTowerStage o
  obtain ⟨U,enc,_⟩ := q.2.1.2.2
  have calls := classicalPlaneSeed_asks (k := weakInstanceBlock o) (tries := 6)
    o.primitive (o.basis s) (o.basis_value s) (o.basis_product s)
    (o.unit s) (o.basis_unit s) q.1.2.2.1 U enc (Classical.choice inferInstance)
    (weakInstanceQuality o 0) q.1.2.2.2 (baseAns cs)
  exact calls.mono (OnInstance.mono (Nat.le_mul_of_pos_left _ (by positivity)))

set_option maxHeartbeats 1700000 in
theorem weakTowerBody_onInstance (cs j : ℕ) (q : WeakTowerQuery (j+1)) :
    (weakTowerBody j q).Asks ((baseAns cs).add (weakTowerCorrect j))
      (Sum.elim (OnInstance (weakTowerDimension q.1.1)) (fun _ => True)) := by
  let o := q.1.1
  let s := weakTowerStage o
  obtain ⟨one,U,enc,degree⟩ := q.2.1.2
  have depth := q.2.1.1
  rw [q.2.2] at depth
  have schedule := weakQualityDepth_bounds (n := weakTowerDegree o) (m := o.conductor)
    (k := weakInstanceBlock o) (weakTowerOrigin_arithmetic o).1 weakGainExponent_pos
  have asks := weakPlaneStage_asks o.primitive (o.basis s) (o.basis_value s)
    (o.coordinates s) (o.basis_coordinates s)
    (fun v a => (o.basis_value s a).symm ▸ o.basis_short s v a)
    (o.basis_product s) (o.unit s) (o.basis_unit s) U q.1.2.2.1 enc (Classical.choice inferInstance)
    schedule.1 schedule.2.1 schedule.2.2.1 (schedule.2.2.2.2 j depth).1
    (weakQualityAt_pow o.conductor.totient (weakTowerDegree o) o.conductor (weakInstanceBlock o) j)
    degree one (weakInstanceQuality o (j+1) : ℚ)
    ((baseAns cs).add (certifiedPlaneAnswers (o.rationalBasis s) (o.multiplication s) (weakInstanceQuality o j)))
  unfold weakTowerBody
  refine Alg.Asks.subst (weakTowerForward_sure cs j o) (asks.tries) ?_
  intro r good
  cases r with
  | inl r => exact .ask good
  | inr r =>
    by_cases v : WeakTowerData.Valid ⟨q.1.1,j,r⟩
    · rw [weakTowerForward_inr j o r v]
      exact .ask trivial
    · simp only [weakTowerForward,dite_eq_right v]
      exact .pure

theorem weakTowerRun_onInstance (cs : ℕ) (j : ℕ) (q : WeakTowerQuery j) :
    (weakTowerProgram.run j q).Asks (baseAns cs) (OnInstance (weakTowerDimension q.1.1)) := by
  induction j with
  | zero => exact weakTowerBase_onInstance cs q
  | succ j ih =>
    change ((weakTowerBody j q).answer (weakTowerProgram.run j)).Asks (baseAns cs) _
    exact Alg.Asks.answer_asked (fun r _ => weakTowerRun_sure cs j r)
      (fun r asked => weakTowerBody_onInstance cs j q (.inl r) asked) fun r asked => by
        obtain ⟨same,_⟩ := weakTowerSubstitution_child cs j q (.inr r) asked
        have eq := congrArg weakTowerDimension same
        exact eq ▸ ih r

theorem weakTowerRun_querySize (cs : ℕ) :
    ∃ᵈ e : ℕ, ∀ (o : SmoothTowerOrigin) (X : ℕ),
      (∀ r, IsFreeTowerPlane o r → leafCount r ≤ X) →
      ∀ j (q : WeakTowerQuery j), q.1.1 = o → leafCount q.1.2.2 ≤ X →
      (weakTowerProgram.run j q).Asks (baseAns cs) (fun r => (InterfaceCode.q r).size ≤
        (leafCount o+(2*weakInstanceDepth o+3)+X+3)^e) := by
  obtain ⟨e,h₀,h₁⟩ := weakTowerLocalQueries cs
  exact ⟨e, fun o X reset => weakTower_closedAsks cs o X reset _ (h₀ o X) (h₁ o X)⟩

end SubexponentialFiltration
