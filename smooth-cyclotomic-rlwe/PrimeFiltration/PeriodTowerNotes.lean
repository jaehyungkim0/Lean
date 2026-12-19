import PrimeFiltration.PeriodTowerSamplingBounds

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot
open scoped ENNReal

theorem periodTowerProperNotes_bounded (cs : ℕ) :
    ∃ N, PBd PeriodTowerProperCtx N ∧ ∀ i : PeriodTowerProperCtx.ι,
      (periodTowerProperBody i.2).Notes ((QL.gaussian cs).add (periodTowerCorrect i.1)).ans
        (fun v => v.size ≤ N i) := by
  obtain ⟨power,size⟩ := periodTowerCorrect_uniform
  have hq : Poly PeriodTowerProperCtx fun i => (i.2.1 : PeriodTowerPlaneData) := ⟨.inp,PBd.two_of_two⟩
  have h := (periodTowerProperCore_bounds cs power hq periodTowerProperCtx_conductor periodTowerProperCtx_room).1
  obtain ⟨N,hN,note⟩ := h.records
  refine ⟨N,hN,fun i => ?_⟩
  let q := i.2
  let c := periodTowerChildFieldData q.1
  let v := periodTowerChildFieldData_valid q.2.1 (periodTowerProper_degree q)
  let t := periodTowerProperCoreTheta q
  let a := (baseAns cs).add (writtenPlaneAnswers c.1 power)
  let f := periodTowerForward (n := c.1) q.1.conductor t i.1
  have dom := (periodTowerProperCore_abides q a).asks
  have pow := periodSchedulerCallTheta_pow (periodTowerProperCoreOk q)
  have dep := periodTowerChildFieldData_depth q
  have qual := periodTowerProperCoreQuality_le q
  have source : (periodTowerProperCore q).Notes a (fun v => v.size ≤ N i) := note i
  have forwarded := source.subst_asked (h := f)
    (fun r o => periodTowerForward_sure v.prime v.odd v.degree_pos v.degree_dvd pow qual dep size r (dom _ o))
    (fun r o => by
      have good := dom r o
      cases r with
      | inl r =>
        dsimp only [f]
        rw [periodTowerForward_inl]
        exact Alg.Notes.ask
      | inr r =>
        have valid := periodTowerForwardData_valid v.prime v.odd v.degree_pos v.degree_dvd pow qual good
        dsimp only [f]
        rw [periodTowerForward_inr (p := q.1.conductor) (Θ := t) r ⟨valid,dep⟩]
        exact Alg.Notes.ask)
  exact forwarded.bind fun _ _ => Alg.Notes.pure

/-- Bounds for the recorded values in the recursive text, which are
needed by the physical program interpreter. -/
theorem periodTowerRunNotes_bounded (cs : ℕ) :
    ∃ a e : ℕ, ∀ {p M H : ℕ}, (M+2)^a ≤ H →
      (∀ k (q : PeriodTowerQuery (k+1)), q.1.conductor = p → periodTowerProperRoom q ≤ M) →
      ∀ k (q : PeriodTowerQuery k), q.1.conductor = p → ∀ B, 1+leafCount q.1 ≤ B → H ≤ B →
      (periodTowerRun k q).Notes (baseAns cs) (fun v => v.size ≤ H*B^e) := by
  obtain ⟨power,size⟩ := periodTowerCorrect_uniform
  obtain ⟨N,hN,note⟩ := periodTowerProperNotes_bounded cs
  obtain ⟨⟨c,a₁,e₁⟩,ln⟩ := hN.exists_two
  obtain ⟨R,rR,short⟩ := periodTowerResetRoom_bounded
  obtain ⟨a₂,lr⟩ := rR.exists_le
  have hq : Poly PeriodTowerBaseCtx fun q => (q.1 : PeriodTowerPlaneData) := Poly.given
  obtain ⟨N₀,hN₀,note₀⟩ := (periodTowerCanonicalBase_feas (ans := fun _ => baseAns cs) hq).records
  obtain ⟨⟨c₀,e₀⟩,ln₀⟩ := hN₀.exists_lt
  let a := c+c₀+a₁+a₂
  let e := max e₀ e₁
  refine ⟨a,e,?_⟩
  intro p M H cap room k
  have lift {j} (hj : j ≤ a) : (M+2)^j ≤ H :=
    (Nat.pow_le_pow_right (by omega) hj).trans cap
  induction k with
  | zero =>
    intro q _ B bq _
    have scale : 2^c₀ ≤ H := (Nat.pow_le_pow_left (by omega) c₀).trans (lift (by dsimp [a]; omega))
    have source : (periodTowerCanonicalBase q).Notes (baseAns cs) (fun v => v.size ≤ N₀ q) := note₀ q
    refine source.mono fun v lv => lv.trans ((ln₀ q).le.trans ?_)
    change 2^c₀*(leafCount q.1+1)^e₀ ≤ H*B^e
    exact Nat.mul_le_mul scale ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by have := BinaryTree.size_pos (QL.enc q.1); omega) (le_max_left ..)))
  | succ k ih =>
    intro q same B bq hB
    have rq := room k q same
    have a₀ : 2^c ≤ (M+2)^c := Nat.pow_le_pow_left (by omega) _
    have ar : (periodTowerProperRoom q+1)^a₁ ≤ (M+2)^a₁ := Nat.pow_le_pow_left (by omega) _
    have aH : 2^c * (periodTowerProperRoom q+1)^a₁ ≤ H :=
      (Nat.mul_le_mul a₀ ar).trans (by rw [← pow_add]; exact lift (by dsimp [a]; omega))
    have own := (note ⟨k,q⟩).mono fun v h => h.trans ((ln ⟨k,q⟩).le.trans (show
        2^c * ((periodTowerProperRoom q+1)^a₁ * (leafCount q.1+1)^e₁) ≤ H*B^e from by
      rw [← mul_assoc]
      exact Nat.mul_le_mul aH ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by have := BinaryTree.size_pos (QL.enc q.1); omega) (le_max_right ..)))))
    have asks := periodTowerProperBody_asks cs power q size
    exact own.answer_asked (fun t _ => periodTowerRun_sure cs k t) fun t reached => by
      obtain ⟨hp,hn,hΘ⟩ := asks (.inr t) reached
      have reset : 1+leafCount t.1 ≤ H := (short ⟨k,q⟩ t.1 hp hn hΘ t.2.1).trans
        ((lr ⟨k,q⟩).trans (show (periodTowerProperRoom q+2)^a₂ ≤ H from
          (Nat.pow_le_pow_left (Nat.add_le_add_right rq 2) _).trans (lift (by dsimp [a]; omega))))
      exact ih t (hp.trans same) B (reset.trans hB) hB

end PrimeFiltration.OneField
