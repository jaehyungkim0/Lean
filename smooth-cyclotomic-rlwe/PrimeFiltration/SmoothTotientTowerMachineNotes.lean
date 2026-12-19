import PrimeFiltration.SmoothTotientTowerMachineRun

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx QL.RankTwo NumberField OneField

private theorem smoothTowerMachineBase_notes (cs : ℕ) :
    let Γ : Ctx := ⟨(smoothTowerMachineSig 0).Query, InterfaceCode.q,
      fun q => leafCount (q.1 : SmoothTowerMachineData)⟩
    ∃ N, PBd Γ N ∧ ∀ q, (smoothTowerMachineBase q).Notes (baseAns cs) (fun v => v.size ≤ N q) := by
  intro Γ
  have hq : Poly Γ fun q => (q.1 : SmoothTowerMachineData) := Poly.given
  obtain ⟨hT,ho⟩ := smoothTowerMachineStage_poly hq
  let w (q : Γ.ι) := writtenImprovementPlaneQuery q.1.scale q.1.shear
  have hw : Poly Γ w := writtenImprovementPlaneQuery_poly hq.sigma_snd.snd.snd.snd.fst
    hq.sigma_snd.snd.snd.snd.snd
  have pos (q : Γ.ι) : (smoothTowerBaseGram q.multiplication q.unit (w q)).PosDef := by
    rw [smoothTowerBaseGram_eq q.products q.unit q.unit_eq q.1.scale q.2.1.dyadic q.1.shear]
    exact posDef_gram q.origin.bottom _
  obtain ⟨N,hN,records⟩ := (smoothTowerBase_feas (Γ := Γ) (ans := fun _ => baseAns cs)
    (smoothTowerMachineData_dimension_poly hq) hT ho hw pos).records
  exact ⟨N,hN,records⟩

/-- Every record emitted by the recursive plane program fits the same
polynomial envelope for the initial query and the reset size. -/
theorem smoothTowerMachineRunNotes_bounded (cs : ℕ) :
    ∃ a e : ℕ,
      ∀ {x : SmoothTowerOrigin} {M H : ℕ}, (M+2)^a ≤ H →
        (∀ j (q : SmoothTowerMachineQuery (j+1)), q.origin = x → q.room ≤ M) →
        ∀ j (q : SmoothTowerMachineQuery j), q.origin = x → ∀ B,
          1+leafCount (q.1 : SmoothTowerMachineData) ≤ B → H ≤ B →
          (smoothTowerMachineProgram.run j q).Notes (baseAns cs) (fun v => v.size ≤ H*B^e) := by
  obtain ⟨N,hN,proper⟩ := (smoothTowerMachineBody_resources cs).1.records
  obtain ⟨N₀,hN₀,base⟩ := smoothTowerMachineBase_notes cs
  obtain ⟨⟨c,j₀,e₁⟩,small⟩ := hN.exists_two
  obtain ⟨⟨c₀,e₀⟩,small₀⟩ := hN₀.exists_lt
  obtain ⟨A,reset⟩ := smoothTowerMachineResetBound
  let a := c+c₀+j₀+A
  let e := max e₀ e₁
  refine ⟨a,e,?_⟩
  intro x M H cap room j
  have lift {k} (hk : k ≤ a) : (M+2)^k ≤ H :=
    (Nat.pow_le_pow_right (by omega) hk).trans cap
  induction j with
  | zero =>
    intro q _ B short _
    have scalar : 2^c₀ ≤ H := (Nat.pow_le_pow_left (by omega) _).trans (lift (by dsimp [a]; omega))
    have own : (smoothTowerMachineBase q).Notes (baseAns cs) (fun v => v.size ≤ N₀ q) := base q
    refine own.mono fun v hv => hv.trans ((small₀ q).le.trans ?_)
    change 2^c₀*(leafCount (q.1 : SmoothTowerMachineData)+1)^e₀ ≤ H*B^e
    exact Nat.mul_le_mul scalar ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  | succ j ih =>
    intro q same B short hB
    have qr := room j q same
    have scalar : 2^c*(q.room+1)^j₀ ≤ H := by
      have l : 2^c ≤ (M+2)^c := Nat.pow_le_pow_left (by omega) _
      have r : (q.room+1)^j₀ ≤ (M+2)^j₀ := Nat.pow_le_pow_left (by omega) _
      exact (Nat.mul_le_mul l r).trans (by rw [← pow_add]; exact lift (by dsimp [a]; omega))
    have source : q.body.Notes ((baseAns cs).add (SmoothTowerMachineQuery.correct (j := j)))
        (fun v => v.size ≤ N ⟨j,q⟩) := proper ⟨j,q⟩
    have own := source.mono fun v hv => hv.trans ((small ⟨j,q⟩).le.trans (show
      2^c*((q.room+1)^j₀*(leafCount (q.1 : SmoothTowerMachineData)+1)^e₁) ≤ H*B^e from by
        rw [← mul_assoc]
        exact Nat.mul_le_mul scalar ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))))
    change (q.body.answer (smoothTowerMachineProgram.run j)).Notes (baseAns cs) _
    refine Alg.Notes.answer_asked own (fun r _ => smoothTowerMachineRun_sure cs j r) fun r reached => ?_
    obtain ⟨field, degree, scale⟩ := q.body_asks cs (.inr r) reached
    have bounded : 1+leafCount (r.1 : SmoothTowerMachineData) ≤ H :=
      (reset j q r field degree scale).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (lift (by dsimp [a]; omega)))
    exact ih r (field.trans same) B (bounded.trans hB) hB

/-- A polynomial bound on the records of an open filtration and its
queries yields a record bound after the recursive substitution. -/
theorem smoothTowerClose_notes {Γ : Ctx} {A : Γ.ι → Type} [∀ i, Enc (A i)]
    {x : Γ.ι → SmoothTowerOrigin} {j : Γ.ι → ℕ}
    {code : ∀ i, Alg (SamplingAndCoins ⊞ smoothTowerMachineSig (j i)) (A i)}
    (cs a e : ℕ)
    (notes : ∀ {x : SmoothTowerOrigin} {M H : ℕ}, (M+2)^a ≤ H →
      (∀ j (q : SmoothTowerMachineQuery (j+1)), q.origin = x → q.room ≤ M) →
      ∀ j (q : SmoothTowerMachineQuery j), q.origin = x → ∀ B,
        1+leafCount (q.1 : SmoothTowerMachineData) ≤ B → H ≤ B →
        (smoothTowerMachineProgram.run j q).Notes (baseAns cs) (fun v => v.size ≤ H*B^e))
    (outer : Feas Γ (fun i => (baseAns cs).add (SmoothTowerMachineQuery.correct (j := j i))) code)
    (origin : ∀ i, (code i).Asks ((baseAns cs).add (SmoothTowerMachineQuery.correct (j := j i)))
      (Sum.elim ⊤ fun q => q.origin = x i))
    {M H : Γ.ι → ℕ} (bound : PBd Γ H) (fits : ∀ i, (M i+2)^a ≤ H i)
    (room : ∀ i k (q : SmoothTowerMachineQuery (k+1)), q.origin = x i → q.room ≤ M i) :
    ∃ N, PBd Γ N ∧ ∀ i, ((code i).answer (smoothTowerMachineProgram.run (j i))).Notes
      (baseAns cs) (fun v => v.size ≤ N i) := by
  obtain ⟨N,hN,own⟩ := outer.records
  obtain ⟨Q,hQ,asks⟩ := outer.asks
  let B i := max (1+Q i) (H i)
  let L i := max (N i) (H i*(B i)^e)
  have hB : PBd Γ B := ((PBd.const 1).add hQ).max bound
  refine ⟨L,hN.max (bound.mul (hB.pow e)),fun i => ?_⟩
  have source : (code i).Notes ((baseAns cs).add (SmoothTowerMachineQuery.correct (j := j i)))
      (fun v => v.size ≤ N i) := own i
  have marks : (code i).Notes ((baseAns cs).add (SmoothTowerMachineQuery.correct (j := j i)))
      (fun v => v.size ≤ L i) := source.mono fun _ sz => sz.trans (le_max_left _ _)
  refine marks.answer_asked (fun q _ => smoothTowerMachineRun_sure cs (j i) q) fun q reached => ?_
  have short := asks i (.inr q) reached
  change ((_ : BinaryTree) ⫶ enc (q.1 : SmoothTowerMachineData)).size ≤ Q i at short
  have length : leafCount (q.1 : SmoothTowerMachineData) ≤ Q i := (Nat.le_add_left _ _).trans short
  exact (notes (fits i) (room i) (j i) q (origin i (.inr q) reached) (B i)
    ((Nat.add_le_add_left length 1).trans (le_max_left _ _)) (le_max_right _ _)).mono
      fun _ sz => sz.trans (le_max_right _ _)

end PrimeFiltration
