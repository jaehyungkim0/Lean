import SubexponentialFiltration.WeakTowerReset

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField

theorem weakTower_closedAsks (cs : ℕ) (o : SmoothTowerOrigin) (X : ℕ)
    (free : ∀ r, IsFreeTowerPlane o r → leafCount r ≤ X)
    (ok : SamplingAndCoins.Query → Prop)
    (base : ∀ q : WeakTowerQuery 0, q.1.1 = o → leafCount q.1.2.2 ≤ X →
      (weakTowerBase q).Asks (baseAns cs) ok)
    (body : ∀ j (q : WeakTowerQuery (j+1)), q.1.1 = o → leafCount q.1.2.2 ≤ X →
      (weakTowerBody j q).Asks ((baseAns cs).add (weakTowerCorrect j)) (Sum.elim ok (fun _ => True))) :
    ∀ j (q : WeakTowerQuery j), q.1.1 = o → leafCount q.1.2.2 ≤ X →
      (weakTowerProgram.run j q).Asks (baseAns cs) ok := by
  intro j
  induction j with
  | zero => exact base
  | succ j ih =>
    intro q source size
    change ((weakTowerBody j q).answer (weakTowerProgram.run j)).Asks (baseAns cs) ok
    exact Alg.Asks.answer_asked (fun r _ => weakTowerRun_sure cs j r)
      (fun r asked => body j q source size (.inl r) asked) fun r asked => by
        obtain ⟨same,small⟩ := weakTowerChild_bound free source size (weakTowerSubstitution_child cs j q (.inr r) asked)
        exact ih r same small

theorem weakTower_closedNotes (cs : ℕ) (o : SmoothTowerOrigin) (X : ℕ)
    (free : ∀ r, IsFreeTowerPlane o r → leafCount r ≤ X)
    (ok : BinaryTree → Prop)
    (base : ∀ q : WeakTowerQuery 0, q.1.1 = o → leafCount q.1.2.2 ≤ X →
      (weakTowerBase q).Notes (baseAns cs) ok)
    (body : ∀ j (q : WeakTowerQuery (j+1)), q.1.1 = o → leafCount q.1.2.2 ≤ X →
      (weakTowerBody j q).Notes ((baseAns cs).add (weakTowerCorrect j)) ok) :
    ∀ j (q : WeakTowerQuery j), q.1.1 = o → leafCount q.1.2.2 ≤ X →
      (weakTowerProgram.run j q).Notes (baseAns cs) ok := by
  intro j
  induction j with
  | zero => exact base
  | succ j ih =>
    intro q source size
    change ((weakTowerBody j q).answer (weakTowerProgram.run j)).Notes (baseAns cs) ok
    exact (body j q source size).answer_asked (fun r _ => weakTowerRun_sure cs j r) fun r asked => by
      obtain ⟨same,small⟩ := weakTowerChild_bound free source size (weakTowerSubstitution_child cs j q (.inr r) asked)
      exact ih r same small

end SubexponentialFiltration
