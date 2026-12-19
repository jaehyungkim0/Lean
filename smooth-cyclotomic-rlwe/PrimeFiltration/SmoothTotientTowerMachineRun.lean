import PrimeFiltration.SmoothTotientTowerMachineReset

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx QL.RankTwo NumberField OneField
open scoped ENNReal

noncomputable def smoothTowerMachineProgram : TowerProgram smoothTowerMachineSig :=
  ⟨smoothTowerMachineBase,fun _ q => q.body⟩

theorem smoothTowerMachineBase_sure (q : SmoothTowerMachineQuery 0) (cs : ℕ) :
    (smoothTowerMachineBase q).Sure (baseAns cs) (SmoothTowerMachineQuery.correct q) := by
  intro a ran
  have ok := smoothTowerBase_sure q.products q.unit q.unit_eq q.origin.bottom q.1.scale q.2.1.dyadic q.1.shear a
    (ran.mono fun _ _ _ => trivial)
  have bound : (6 : ℚ) ≤ primePowerTowerQuality q.origin.conductor q.origin.cap := by
    have h : 6 ≤ primePowerTowerQuality q.origin.conductor q.origin.cap := by
      unfold primePowerTowerQuality
      calc
        6 ≤ 2^224 := by decide
        _ ≤ 2^224*q.origin.conductor^64 := Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos _) _)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    exact_mod_cast h
  exact smoothPlaneCorrect_relax q.rationalBasis q.2.1.dyadic q.1.shear bound ok

theorem smoothTowerMachineRun_sure (cs : ℕ) (j : ℕ) (q : SmoothTowerMachineQuery j) :
    (smoothTowerMachineProgram.run j q).Sure (baseAns cs) (SmoothTowerMachineQuery.correct q) :=
  smoothTowerMachineProgram.sure (baseAns cs) (fun j => SmoothTowerMachineQuery.correct (j := j))
    (fun q => smoothTowerMachineBase_sure q cs) (fun _ q => q.body_sure cs) j q

theorem smoothTowerMachineBase_asks (q : SmoothTowerMachineQuery 0) (cs : ℕ) :
    (smoothTowerMachineBase q).Asks (baseAns cs) (fun _ => False) := by
  unfold smoothTowerMachineBase smoothTowerBase gaussReduce
  refine (Alg.Asks.loop_forall fun b => ?_).bind fun _ _ => Alg.Asks.pure
  unfold gaussRound
  exact Alg.Asks.step.bind fun _ _ => Alg.Asks.pure

theorem SmoothTowerMachineQuery.sampleRank_le {j : ℕ} (q : SmoothTowerMachineQuery (j+1)) :
    q.sampleRank ≤ q.room^2 := by
  let δ := 2*q.lattice.1
  let D := (setting q.parOk).D
  have nle : q.origin.index j+1 ≤ q.room :=
    ((q.origin.index_succ j).trans_le (q.origin.dimensions j).2).trans (le_max_left _ _)
  have V : (1+2*D)^(δ*(δ-1)/2) ≤ q.room := by
    have exponent : δ * (δ-1) / 2 ≤ δ^2 := by
      exact (Nat.div_le_self ..).trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
    have le : (1+2*D)^(δ*(δ-1)/2) ≤ QL.room δ (2*D) := by
      unfold QL.room
      exact (Nat.pow_le_pow_right (by positivity) exponent).trans (Nat.pow_le_pow_left (by omega) _)
    exact le.trans (le_max_right _ _)
  unfold SmoothTowerMachineQuery.sampleRank periodSchedulerSamplingRank
  rw [pow_two]
  exact Nat.mul_le_mul nle V

theorem smoothTowerMachineQueryLength_bounded (cs : ℕ) :
    ∃ Q, PBd SmoothTowerMachineBodyCtx Q ∧ ∀ (w : SmoothTowerMachineBodyCtx.ι),
      (w.2.body).Asks ((QL.gaussian cs).add (SmoothTowerMachineQuery.correct (j := w.1))).ans
        (Sum.elim (fun q => (InterfaceCode.q (S := SamplingAndCoins) q).size ≤ Q w) ⊤) := by
  obtain ⟨_,_,Q,_,_,_,hQ,_,_,run⟩ := (smoothTowerMachineBody_vegas cs).runs
  refine ⟨Q,hQ,fun i => (run i).asks.mono ?_⟩
  intro q b
  cases q with
  | inl r => exact (Nat.le_add_left ..).trans b
  | inr r => trivial

set_option maxHeartbeats 5600000 in
theorem smoothTowerMachineRunResources_exists (cs : ℕ) :
    ∃ᵈ R : BinaryTree, ∃ a e : ℕ,
    ∀ {x : SmoothTowerOrigin} {M H : ℕ}, (M+2)^a ≤ H →
      (∀ j (q : SmoothTowerMachineQuery (j+1)), q.origin = x → q.room ≤ M) →
    ∀ j (q : SmoothTowerMachineQuery j), q.origin = x → ∀ B, 1+leafCount (q.1 : SmoothTowerMachineData) ≤ B →
    Solves (QL.gaussian cs) R (InterfaceCode.q (S := smoothTowerMachineSig j) q)
      (smoothTowerMachineProgram.run j q) (SmoothTowerMachineQuery.correct q) (periodTowerTime H e j B : ℕ) ∧
    Thrifty (baseAns cs) R (InterfaceCode.q (S := smoothTowerMachineSig j) q)
      (smoothTowerMachineProgram.run j q) ((j+1)*(H*(max B H)^e)) ∧
    (smoothTowerMachineProgram.run j q).Asks (baseAns cs)
      (fun r => OnInstance H r ∧ (InterfaceCode.q (S := SamplingAndCoins) r).size ≤ H*(max B H)^e) := by
  obtain ⟨R,⟨Y₀,Z₀,y₀,z₀,base⟩,Y,Z,y,z,above⟩ := smoothTowerMachineCompiled_exists cs
  obtain ⟨Q,qBd,query⟩ := smoothTowerMachineQueryLength_bounded cs
  obtain ⟨A,reset⟩ := smoothTowerMachineResetBound
  obtain ⟨⟨c₀,e₀⟩,baseBd⟩ := (y₀.max z₀).exists_lt
  obtain ⟨⟨c,a₁,e₁⟩,bodyBd⟩ := ((y.max z).max qBd).exists_two
  let a := c₀+c+a₁+A+2
  let e := max e₀ e₁
  refine ⟨R,a,e,?_⟩
  intro x M H cap room
  have H0 : 0 < H := (Nat.pow_pos (by omega)).trans_le cap
  have liftBound {r : ℕ} (rle : r ≤ a) : (M+2)^r ≤ H :=
    (Nat.pow_le_pow_right (by omega) rle).trans cap
  let len (j : ℕ) (q : SmoothTowerMachineQuery j) := 1+leafCount (q.1 : SmoothTowerMachineData)
  have baseBound (q : SmoothTowerMachineQuery 0) :
      max (Y₀ q) (Z₀ q) ≤ H*(len 0 q)^e := by
    have cH : 2^c₀ ≤ H := (Nat.pow_le_pow_left (by omega) _).trans (liftBound (by dsimp [a]; omega))
    exact (baseBd q).le.trans (by
      change 2^c₀*(leafCount (q.1 : SmoothTowerMachineData)+1)^e₀ ≤ _
      rw [add_comm (leafCount (q.1 : SmoothTowerMachineData)) 1]
      exact Nat.mul_le_mul cH (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have properBound (j : ℕ) (q : SmoothTowerMachineQuery (j+1)) (qp : q.origin = x) :
      max (max (Y ⟨j,q⟩) (Z ⟨j,q⟩)) (Q ⟨j,q⟩) ≤ H*(len (j+1) q)^e := by
    have scalar : 2^c*(q.room+1)^a₁ ≤ H := by
      have left : 2^c ≤ (M+2)^c := Nat.pow_le_pow_left (by omega) _
      have right : (q.room+1)^a₁ ≤ (M+2)^a₁ := Nat.pow_le_pow_left (by have := room j q qp; omega) _
      refine (Nat.mul_le_mul left right).trans ?_
      rw [← pow_add]
      exact liftBound (by dsimp [a]; omega)
    refine (bodyBd ⟨j,q⟩).le.trans ?_
    change 2^c*((q.room+1)^a₁*(leafCount (q.1 : SmoothTowerMachineData)+1)^e₁) ≤ _
    rw [← mul_assoc, add_comm (leafCount (q.1 : SmoothTowerMachineData)) 1]
    exact Nat.mul_le_mul scalar (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have ask (j : ℕ) (q : SmoothTowerMachineQuery (j+1)) (qp : q.origin = x) :
      (q.body).Asks ((QL.gaussian cs).add (SmoothTowerMachineQuery.correct (j := j))).ans
        (Sum.elim (fun r => OnInstance H r ∧
          (InterfaceCode.q (S := SamplingAndCoins) r).size ≤ H*(len (j+1) q)^e)
          (fun r : SmoothTowerMachineQuery j => r.origin = x ∧ len j r ≤ H)) := by
    refine ((q.body_asks cs).and (query ⟨j,q⟩)).mono fun r hb => ?_
    cases r with
    | inl r =>
      have D := q.sampleRank_le.trans ((Nat.pow_le_pow_left ((room j q qp).trans (by omega)) 2).trans
        (liftBound (by dsimp [a]; omega)))
      exact ⟨OnInstance.mono D r hb.1,hb.2.trans ((le_max_right _ _).trans (properBound j q qp))⟩
    | inr r =>
      obtain ⟨same,dim,scale⟩ := hb.1
      refine ⟨same.trans qp,(reset j q r same dim scale).trans ?_⟩
      exact (Nat.pow_le_pow_left (Nat.add_le_add_right (room j q qp) 2) _).trans
        (liftBound (by dsimp [a]; omega))
  let valid (j : ℕ) (q : SmoothTowerMachineQuery j) := q.origin = x
  let correct := fun j => SmoothTowerMachineQuery.correct (j := j)
  have rset (j : ℕ) (q : SmoothTowerMachineQuery (j+1)) (qp : valid _ q) :
    (q.body).Asks ((QL.gaussian cs).add (correct j)).ans
      (Sum.elim ⊤ fun r => valid j r ∧ len j r ≤ H) :=
    (ask j q qp).mono fun r hv => by cases r; exacts [trivial,hv]
  intro j q pq B short
  refine ⟨smoothTowerMachineProgram.solves H0 correct len valid ?_ ?_ rset j q pq B (by omega) short,
    smoothTowerMachineProgram.thrifty correct len valid (smoothTowerMachineRun_sure cs) ?_ ?_ rset j q pq (max B H)
      (short.trans (le_max_left _ _)) (le_max_right _ _),
    smoothTowerMachineProgram.sampling correct len valid (smoothTowerMachineRun_sure cs) ?_ ask j q pq (max B H)
      (short.trans (le_max_left _ _)) (le_max_right _ _)⟩
  · exact fun r _ => (base r).1.mono (Nat.cast_le.2 ((le_max_left _ _).trans (baseBound r)))
  · exact fun j r pr => (above j r).1.mono (Nat.cast_le.2 ((le_max_left _ _).trans
      ((le_max_left _ _).trans (properBound j r pr))))
  · exact fun r _ => (base r).2.mono ((le_max_right _ _).trans (baseBound r))
  · exact fun j r pr => (above j r).2.mono ((le_max_right _ _).trans
      ((le_max_left _ _).trans (properBound j r pr)))
  · exact fun r _ => (smoothTowerMachineBase_asks r cs).mono fun _ => False.elim

end PrimeFiltration
