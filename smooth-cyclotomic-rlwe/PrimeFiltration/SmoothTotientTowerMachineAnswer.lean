import PrimeFiltration.SmoothTotientTowerMachineRun
import PrimeFiltration.PeriodTopTowerAnswer

namespace PrimeFiltration

open QL QL.P01 QL.Approx Module NumberField OneField
open scoped ENNReal

theorem smoothTowerMachineAnswerSize :
    ∃ power, ∀ j (q : SmoothTowerMachineQuery j) a, SmoothTowerMachineQuery.correct q a →
      writtenPlaneAnswers q.1.1 power (writtenImprovementPlaneQuery q.1.scale q.1.shear) a := by
  let I := Σ j, SmoothTowerMachineQuery j
  let : ∀ i : I, NeZero i.2.origin.conductor := fun _ => inferInstance
  let : ∀ i : I, IsTotallyReal (i.2.origin.field i.1) := fun _ => inferInstance
  have bounded (i : I) (v : Place (i.2.origin.field i.1)) k :
      |v (i.2.basis k : i.2.origin.field i.1)| ≤ i.2.origin.conductor :=
    (i.2.basis_localizes k).symm ▸ i.2.short_basis k v
  obtain ⟨power,valid⟩ := smoothTowerCorrect_uniform (ι := I) (p := fun i => i.2.origin.conductor)
    (cap := fun i => i.2.origin.cap) (F := fun i => i.2.origin.field i.1) (fun i => i.2.basis) bounded
    (fun i => i.2.rank.trans_le (i.2.origin.dimensions i.1).2)
  refine ⟨power,fun j q a h => ?_⟩
  have same : q.basis.localizationLocalization ℚ (nonZeroDivisors ℤ) (q.origin.field j) =
      q.rationalBasis := by
    ext k
    rw [Basis.localizationLocalization_apply]
    exact congrArg Subtype.val (q.basis_localizes k)
  have good := valid ⟨j,q⟩ q.read a
  change smoothPlaneCorrect (q.basis.localizationLocalization ℚ (nonZeroDivisors ℤ) (q.origin.field j))
    q.read a → _ at good
  rw [same] at good
  exact good h

set_option maxRecDepth 2000 in
set_option maxHeartbeats 3600000 in
/-- Close a written algorithm over the compiled tower. Its time is the
local polynomial times the recursive time bound at unit input length. -/
theorem smoothTowerClose_vegas {Γ : Ctx} {A : Γ.ι → Type} [∀ i, Enc (A i)]
    {j : Γ.ι → ℕ} {x : Γ.ι → SmoothTowerOrigin}
    {code : ∀ i, Alg (SamplingAndCoins ⊞ smoothTowerMachineSig (j i)) (A i)}
    {P : ∀ i, A i → Prop} {D : Γ.ι → ℕ}
    (cs : ℕ) (R : BinaryTree) (a e : ℕ)
    (resource : ∀ {origin : SmoothTowerOrigin} {M H : ℕ}, (M+2)^a ≤ H →
      (∀ k (q : SmoothTowerMachineQuery (k+1)), q.origin = origin → q.room ≤ M) →
      ∀ k (q : SmoothTowerMachineQuery k), q.origin = origin →
        ∀ B, 1+leafCount (q.1 : SmoothTowerMachineData) ≤ B →
        Solves (QL.gaussian cs) R (InterfaceCode.q (S := smoothTowerMachineSig k) q)
          (smoothTowerMachineProgram.run k q) (SmoothTowerMachineQuery.correct q) (periodTowerTime H e k B : ℕ) ∧
        Thrifty (baseAns cs) R (InterfaceCode.q (S := smoothTowerMachineSig k) q)
          (smoothTowerMachineProgram.run k q) ((k+1)*(H*(max B H)^e)) ∧
        (smoothTowerMachineProgram.run k q).Asks (baseAns cs)
          (fun r => OnInstance H r ∧ (InterfaceCode.q (S := SamplingAndCoins) r).size ≤ H*(max B H)^e))
    (outer : Vegas Γ (fun i => (QL.gaussian cs).add (SmoothTowerMachineQuery.correct (j := j i))) code P 1)
    (asks : ∀ i, (code i).Asks ((baseAns cs).add (SmoothTowerMachineQuery.correct (j := j i)))
      (Sum.elim (OnInstance (D i)) (fun r => r.origin = x i)))
    (level : PBd Γ j) :
    ∀ {M H : Γ.ι → ℕ},
      PBd Γ H → (∀ i, (M i+2)^a ≤ H i) →
      (∀ i k (q : SmoothTowerMachineQuery (k+1)), q.origin = x i → q.room ≤ M i) →
      let run i := (code i).answer (smoothTowerMachineProgram.run (j i))
      (Vegas Γ (fun _ => QL.gaussian cs) run P
        (fun i => ↑(periodTowerTime (H i) e (j i) 1 + 1 : ℕ))) ∧
      ∀ i, (run i).Asks (baseAns cs) (OnInstance (max (D i) (H i))) := by
  obtain ⟨power,size⟩ := smoothTowerMachineAnswerSize
  intro M H hH fits room run
  let ans i := ((QL.gaussian cs).add (SmoothTowerMachineQuery.correct (j := j i))).ans
  let S i := smoothTowerMachineSig (j i)
  let Δ := Γ.query S fun i q => (code i).Asked (ans i) (.inr q)
  let q (i : Δ.ι) := i.2.1
  let beta (i : Δ.ι) := 1+leafCount ((q i).1 : SmoothTowerMachineData)
  let τ i := periodTowerTime (H i) e (j i) 1 + 1
  have qq : Poly Δ fun i => ((q i).1 : SmoothTowerMachineData) := Poly.query
  have bound : PBd Δ beta := (PBd.const 1).add qq.leafCount
  have hypo : PBd Δ fun i => H i.1 * (max (beta i) (H i.1))^e :=
    hH.weaken.mul ((bound.max hH.weaken).pow e)
  have one (i : Γ.ι) : (1:ℝ≥0∞) ≤ (τ i : ℕ) := by exact_mod_cast Nat.le_add_left 1 _
  have inner : Vegas Δ (fun _ => QL.gaussian cs) (fun i => smoothTowerMachineProgram.run (j i.1) (q i))
      (fun i => SmoothTowerMachineQuery.correct (q i)) (fun i => ↑(τ i.1 : ℕ)) := by
    refine Vegas.of_program (R := R) qq.1 (bound.pow e) hypo
      (((PBd.const 1).add (smoothTowerMachineData_query_poly qq).leafCount).pow power)
      ((level.weaken.add (.const 1)).mul hypo) (fun i => one i.1) (fun i => ?_)
    have same : (q i).origin = x i.1 := asks i.1 (.inr (q i)) i.2.2
    obtain ⟨time,space,calls⟩ := resource (fits i.1) (room i.1) (j i.1) (q i) same (beta i) le_rfl
    refine ⟨time.mono ?_,calls.mono fun _ h => h.2,fun out ends => ?_,space⟩
    · rw [periodTowerTime_factor,Nat.cast_mul]
      exact mul_le_mul_left (show (↑(periodTowerTime (H i.1) e (j i.1) 1) : ℝ≥0∞) ≤ ↑(τ i.1) from
        Nat.cast_le.2 (Nat.le_succ _)) _
    · exact size (j i.1) (q i) out (smoothTowerMachineRun_sure cs (j i.1) (q i) out ends)
  refine ⟨outer.answer inner one,fun i => ?_⟩
  refine Alg.Asks.answer_asked (fun q _ => smoothTowerMachineRun_sure cs (j i) q)
    (fun r h => OnInstance.mono (le_max_left _ _) r (asks i (.inl r) h)) fun r h => ?_
  have same := asks i (.inr r) h
  have res := resource (fits i) (room i) (j i) r same _ le_rfl
  exact res.2.2.mono fun q hr => OnInstance.mono (le_max_right _ _) q hr.1

end PrimeFiltration
