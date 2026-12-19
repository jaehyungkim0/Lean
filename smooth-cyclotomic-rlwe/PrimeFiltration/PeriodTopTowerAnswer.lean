import PrimeFiltration.PeriodTopContext
import PrimeFiltration.PeriodTowerDyadicCap

namespace PrimeFiltration.OneField

open QL QL.P01
open scoped ENNReal

/-- The closed top-level scheduler returns written exact filtration rows
and has only Gaussian and fair-bit requests. -/
noncomputable def PeriodTopInstance.closedHigher (x : PeriodTopInstance) (rk : 2 ≤ x.input.rank) :
    Alg SamplingAndCoins (List (List (List ℤ))) :=
  (x.openHigher rk).answer (periodTowerRun x.stage)

theorem periodTowerTime_factor (H e k B : ℕ) :
    periodTowerTime H e k B = periodTowerTime H e k 1 * B^e := by
  cases k <;> simp [periodTowerTime,mul_assoc,mul_left_comm,mul_comm]

set_option maxRecDepth 1800 in
set_option maxHeartbeats 4900000 in
/-- Use the checked tree program for the tower as the continuation of a
top-level call. The tour through the tower appears as a size-independent
time factor. -/
theorem periodTopTowerAnswer_vegas {Γ : Ctx} (cs : ℕ) {x : Γ.ι → PeriodTopHighInput}
    {M H : Γ.ι → ℕ} {R : BinaryTree} {a e : ℕ}
    (outer : Vegas Γ (fun i => (QL.gaussian cs).add (periodTowerCorrect (x i).1.stage))
      (fun i => (x i).1.openHigher (x i).2)
      (fun i => IsFiltrationOver (x i).1.toPeriodTopFieldInput.basis (x i).1.input.lattice (x i).1.lattice) 1)
    (hH : PBd Γ H) (hd : PBd Γ fun i => (x i).1.stage)
    (fits : ∀ i, (M i+2)^a ≤ H i)
    (room : ∀ i j (q : PeriodTowerQuery (j+1)), q.1.conductor = (x i).1.input.conductor →
      periodTowerProperRoom q ≤ M i)
    (resource : ∀ {p M H : ℕ}, (M+2)^a ≤ H →
      (∀ k (q : PeriodTowerQuery (k+1)), q.1.conductor = p → periodTowerProperRoom q ≤ M) →
      ∀ k (q : PeriodTowerQuery k), q.1.conductor = p → ∀ B, 1+leafCount q.1 ≤ B →
      Solves (QL.gaussian cs) R (InterfaceCode.q (S := periodTowerSig k) q)
        (periodTowerRun k q) (periodTowerCorrect k q) (periodTowerTime H e k B : ℕ) ∧
      Thrifty (baseAns cs) R (InterfaceCode.q (S := periodTowerSig k) q)
        (periodTowerRun k q) ((k+1)*(H*(max B H)^e)) ∧
      (periodTowerRun k q).Asks (baseAns cs)
        (fun r => OnInstance H r ∧ (InterfaceCode.q (S := SamplingAndCoins) r).size ≤ H*(max B H)^e)) :
    Vegas Γ (fun _ => QL.gaussian cs) (fun i => (x i).1.closedHigher (x i).2)
      (fun i => IsFiltrationOver (x i).1.toPeriodTopFieldInput.basis (x i).1.input.lattice (x i).1.lattice)
      (fun i => ↑(periodTowerTime (H i) e (x i).1.stage 1 + 1 : ℕ)) := by
  obtain ⟨power,size⟩ := periodTowerCorrect_uniform
  let d i := (x i).1.stage
  let ans i := ((QL.gaussian cs).add (periodTowerCorrect (d i))).ans
  let S i := periodTowerSig (d i)
  let Δ := Γ.query S fun i q => ((x i).1.openHigher (x i).2).Asked (ans i) (.inr q)
  let q (i : Δ.ι) := i.2.1
  let v (i : Δ.ι) : PeriodTowerPlaneData := (q i).1
  let B (i : Δ.ι) := 1+leafCount (v i)
  let τ i := periodTowerTime (H i) e (d i) 1 + 1
  have qq : Poly Δ v := Poly.query
  have beta : PBd Δ B := (PBd.const 1).add qq.leafCount
  have hypo : PBd Δ fun i => H i.1 * (max (B i) (H i.1))^e :=
    hH.weaken.mul ((beta.max hH.weaken).pow e)
  have one (i : Γ.ι) : (1:ℝ≥0∞) ≤ (τ i : ℕ) := by exact_mod_cast Nat.le_add_left 1 _
  have inner : Vegas Δ (fun _ => QL.gaussian cs) (fun i => periodTowerRun (d i.1) (q i))
      (fun i => periodTowerCorrect (d i.1) (q i)) (fun i => ↑(τ i.1 : ℕ)) := by
    refine Vegas.of_program (R := R) qq.1 (beta.pow e) hypo
      (((PBd.const 1).add (periodTowerPlaneData_query_poly qq).leafCount).pow power)
      ((hd.weaken.add (.const 1)).mul hypo) (fun i => one i.1) (fun i => ?_)
    have asks := ((x i.1).1.openHigher_abides (x i.1).2 cs power size).asks
    have same : (v i).conductor = (x i.1).1.input.conductor := (asks (.inr (q i)) i.2.2).1
    obtain ⟨time,space,calls⟩ := resource (fits i.1) (room i.1) (d i.1) (q i) same (B i) le_rfl
    refine ⟨time.mono ?_,calls.mono fun _ h => h.2,fun out ends => ?_,space⟩
    · rw [periodTowerTime_factor,Nat.cast_mul]
      exact mul_le_mul_left (show (↑(periodTowerTime (H i.1) e (d i.1) 1) : ℝ≥0∞) ≤ ↑(τ i.1) from
        Nat.cast_le.2 (Nat.le_succ _)) _
    · exact size (v i) (q i).2.1 out (periodTowerRun_sure cs (d i.1) (q i) out ends)
  exact outer.answer inner one

end PrimeFiltration.OneField
