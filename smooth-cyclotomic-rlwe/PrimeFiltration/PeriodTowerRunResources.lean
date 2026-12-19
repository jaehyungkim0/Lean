import PrimeFiltration.PeriodTowerSamplingBounds

namespace PrimeFiltration.OneField

open QL
open scoped ENNReal

set_option maxRecDepth 1500 in
set_option maxHeartbeats 4200000 in
/-- A single executable oracle for all conductors and depths, with
explicit lifted local bounds for time, stack and sampling. -/
theorem periodTowerRunResources_exists (cs : ℕ) :
    ∃ᵈ R : BinaryTree, ∃ a e : ℕ,
    ∀ {p M H : ℕ}, (M+2)^a ≤ H →
      (∀ k (q : PeriodTowerQuery (k+1)), q.1.conductor = p → periodTowerProperRoom q ≤ M) →
    ∀ k (q : PeriodTowerQuery k), q.1.conductor = p → ∀ B, 1+leafCount q.1 ≤ B →
    Solves (QL.gaussian cs) R (InterfaceCode.q (S := periodTowerSig k) q)
      (periodTowerRun k q) (periodTowerCorrect k q) (periodTowerTime H e k B : ℕ) ∧
    Thrifty (baseAns cs) R (InterfaceCode.q (S := periodTowerSig k) q)
      (periodTowerRun k q) ((k+1)*(H*(max B H)^e)) ∧
    (periodTowerRun k q).Asks (baseAns cs)
      (fun r => OnInstance H r ∧ (InterfaceCode.q (S := SamplingAndCoins) r).size ≤ H*(max B H)^e) := by
  obtain ⟨R,⟨Y₀,Z₀,y₀,z₀,base⟩,Y,Z,y,z,above⟩ := periodTowerCompiled_exists cs
  obtain ⟨Q,qBd,query⟩ := periodTowerProperQueryLength_bounded cs
  obtain ⟨B,bBd,reset⟩ := periodTowerResetRoom_bounded
  obtain ⟨sizePower,size⟩ := periodTowerCorrect_uniform
  obtain ⟨⟨c₀,e₀⟩,baseBd⟩ := (y₀.max z₀).exists_lt
  obtain ⟨⟨c,a₁,e₁⟩,bodyBd⟩ := ((y.max z).max qBd).exists_two
  obtain ⟨a₂,resetBd⟩ := bBd.exists_le
  let a := c₀+c+a₁+a₂+2
  let e := max e₀ e₁
  refine ⟨R,a,e,?_⟩
  intro p M H cap room
  have H0 : 0 < H := (Nat.pow_pos (by omega)).trans_le cap
  have liftBound {r : ℕ} (rle : r ≤ a) : (M+2)^r ≤ H :=
    (Nat.pow_le_pow_right (by omega) rle).trans cap
  have baseBound (q : PeriodTowerQuery 0) :
      max (Y₀ q) (Z₀ q) ≤ H*(1+leafCount q.1)^e := by
    have cH : 2^c₀ ≤ H := (Nat.pow_le_pow_left (by omega) _).trans (liftBound (by dsimp [a]; omega))
    exact (baseBd q).le.trans (by
      change 2^c₀*(leafCount q.1+1)^e₀ ≤ _
      rw [add_comm (leafCount q.1) 1]
      exact Nat.mul_le_mul cH (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have properBound (j : ℕ) (q : PeriodTowerQuery (j+1)) (qp : q.1.conductor = p) :
      max (max (Y ⟨j,q⟩) (Z ⟨j,q⟩)) (Q ⟨j,q⟩) ≤ H*(1+leafCount q.1)^e := by
    have scalar : 2^c*(periodTowerProperRoom q+1)^a₁ ≤ H := by
      have a' : 2^c ≤ (M+2)^c := Nat.pow_le_pow_left (by omega) _
      have b' : (periodTowerProperRoom q+1)^a₁ ≤ (M+2)^a₁ :=
        Nat.pow_le_pow_left (by have := room j q qp; omega) _
      refine (Nat.mul_le_mul a' b').trans ?_
      rw [← pow_add]
      exact liftBound (by dsimp [a]; omega)
    refine (bodyBd ⟨j,q⟩).le.trans ?_
    change 2^c*((periodTowerProperRoom q+1)^a₁*(leafCount q.1+1)^e₁) ≤ _
    rw [← mul_assoc, add_comm (leafCount q.1) 1]
    exact Nat.mul_le_mul scalar (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have ask (j : ℕ) (q : PeriodTowerQuery (j+1)) (qp : q.1.conductor = p) :
      (periodTowerProperBody q).Asks ((QL.gaussian cs).add (periodTowerCorrect j)).ans
        (Sum.elim (fun r => OnInstance H r ∧
          (InterfaceCode.q (S := SamplingAndCoins) r).size ≤ H*(1+leafCount q.1)^e)
          (fun r : PeriodTowerQuery j => r.1.conductor = p ∧ 1+leafCount r.1 ≤ H)) := by
    have ask₁ := periodTowerProperBody_asks cs sizePower q size
    have ask₂ := query ⟨j,q⟩
    refine (ask₁.and ask₂).mono fun r hb => ?_
    cases r with
    | inl r =>
      have D := (periodTowerProperCoreD_le q).trans
        ((Nat.pow_le_pow_left (room j q qp |>.trans (by omega)) 2).trans (liftBound (by dsimp [a]; omega)))
      exact ⟨OnInstance.mono D r hb.1,hb.2.trans ((le_max_right _ _).trans (properBound j q qp))⟩
    | inr r =>
      obtain ⟨hp,hn,hΘ⟩ := hb.1
      have short := reset ⟨j,q⟩ r.1 hp hn hΘ r.2.1
      refine ⟨hp.trans qp, short.trans ((resetBd ⟨j,q⟩).trans ?_)⟩
      change (periodTowerProperRoom q+2)^a₂ ≤ H
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right (room j q qp) 2) _).trans (liftBound (by dsimp [a]; omega))
  have rset (j : ℕ) (q : PeriodTowerQuery (j+1)) (qp : q.1.conductor = p) :
    (periodTowerProperBody q).Asks ((QL.gaussian cs).add (periodTowerCorrect j)).ans
      (Sum.elim ⊤ fun r : PeriodTowerQuery j => r.1.conductor = p ∧ 1+leafCount r.1 ≤ H) :=
    (ask j q qp).mono fun r hv => by cases r; exacts [trivial,hv]
  intro k q pq W short
  refine ⟨periodTowerRun_solves H0 ?_ ?_ rset k q pq W short,
    periodTowerRun_thrifty ?_ ?_ rset k q pq (max W H) (short.trans (le_max_left _ _)) (le_max_right _ _),
    periodTowerRun_sampling ask k q pq (max W H) (short.trans (le_max_left _ _)) (le_max_right _ _)⟩
  · exact fun r _ => (base r).1.mono (Nat.cast_le.2 ((le_max_left _ _).trans (baseBound r)))
  · exact fun j r pr => (above j r).1.mono (Nat.cast_le.2 ((le_max_left _ _).trans
      ((le_max_left _ _).trans (properBound j r pr))))
  · exact fun r _ => (base r).2.mono ((le_max_right _ _).trans (baseBound r))
  · exact fun j r pr => (above j r).2.mono ((le_max_right _ _).trans
      ((le_max_left _ _).trans (properBound j r pr)))

end PrimeFiltration.OneField
