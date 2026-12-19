import PrimeFiltration.PeriodTopQuasi
import PrimeFiltration.PeriodTopHighNotes
import QL.P01.Zero.Trusted.Finder

namespace PrimeFiltration.OneField

open QL QL.P01 QL.ModuleLattices Real
open scoped ENNReal

noncomputable abbrev periodTopMass (C a : ℕ) (x : PeriodTopHighInput) : ℕ :=
  periodTopBudgetDegree C a x.1 * (1+leafCount x.1.input)

noncomputable def periodTopDim (C a : ℕ) (x : PeriodTopHighInput) : ℕ :=
  max (x.1.samplingDim x.2) (periodTopTowerShare C a x)

theorem periodTopBudgetDegree_eq (C a : ℕ) (x : PeriodTopHighInput) :
    periodTopBudgetDegree C a x.1 = 2^(periodTopClosedRoom C a x).size := by
  unfold periodTopBudgetDegree periodTopBudgetRoom
  rw [dite_eq_left x.2]

theorem periodTopMass_ge (C a : ℕ) (x : PeriodTopHighInput) : 2 ≤ periodTopMass C a x := by
  have leaf : 1 ≤ leafCount x.1.input := BinaryTree.size_pos _
  have N : 0 < periodTopBudgetDegree C a x.1 := by unfold periodTopBudgetDegree; positivity
  exact (by omega : 2 ≤ 1+leafCount x.1.input).trans (Nat.le_mul_of_pos_left _ N)

theorem periodTopClosedBound_power (C a : ℕ) {f : PeriodTopHighInput → ℕ}
    (h : PBd (periodTopClosedCtx C a) f) :
    ∃ d : ℕ, ∀ x : PeriodTopHighInput, f x ≤ (periodTopMass C a x)^d := by
  obtain ⟨⟨c,j,k⟩,b⟩ := h.exists_two
  refine ⟨c+(j+k),fun x => (b x).le.trans ?_⟩
  let N := periodTopBudgetDegree C a x.1
  let M := periodTopMass C a x
  have W : periodTopClosedRoom C a x + 1 ≤ N := by
    rw [show N = _ from periodTopBudgetDegree_eq C a x]
    exact Nat.lt_size_self _
  have B : 0 < 1+leafCount x.1.input := by omega
  have n : 0 < N := (Nat.succ_pos _).trans_le W
  have m : 0 < M := Nat.mul_pos n B
  have c' : 2^c ≤ M^c := Nat.pow_le_pow_left (periodTopMass_ge C a x) _
  have j' : (periodTopClosedRoom C a x+1)^j * (leafCount x.1.input+1)^k ≤ M^(j+k) := by
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left W _) (Nat.pow_le_pow_left (by omega : leafCount x.1.input+1 ≤ 1+leafCount x.1.input) _)).trans
      (pow_mul_pow_le n B le_rfl)
  rw [pow_add]
  exact Nat.mul_le_mul c' j'

set_option maxHeartbeats 4500000 in
theorem periodTopSamples (cs : ℕ) :
    ∃ᵈ (F : Tape.Source), ∃ C a A : ℕ, ∀ x : PeriodTopHighInput,
      Part3.Samples F.oracle cs x.1.input (x.1.closedHigher x.2) ⊤ (periodTopDim C a x)
        ((periodTopMass C a x)^A)
        (2 ^ ((A:ℝ)*log (2*(periodTopBudgetDegree C a x.1:ℝ))^2) * (periodTopMass C a x)^A) ∧
      (x.1.closedHigher x.2).Asks (baseAns (2*cs)) (OnInstance (periodTopDim C a x)) ∧
      (x.1.closedHigher x.2).Sure (baseAns (2*cs))
        (fun rows => IsFiltrationOver x.1.basis x.1.input.lattice x.1.lattice rows ∧
          leafCount rows ≤ (periodTopMass C a x)^A) := by
  obtain ⟨C,a,e,higher,calls,N,hN,notes⟩ := periodTopHighRuntime_notes (2*cs)
  obtain ⟨R,Y,Q,O,Z,hY,hQ,hO,hZ,run⟩ := higher.runs
  let Γ := periodTopClosedCtx C a
  let B (x : PeriodTopHighInput) := max (leafCount x.1.input) (max (N x) (max (Y x) (max (Q x) (max (O x) (Z x)))))
  have hB : PBd Γ B := PBd.two_of_two.max (hN.max (hY.max (hQ.max (hO.max hZ))))
  obtain ⟨b,short⟩ := periodTopClosedBound_power C a hB
  let U (x : PeriodTopHighInput) := x.1.closedHigher x.2
  let A₀ := 4*(e+3)
  have within (x : PeriodTopHighInput) :
      RunsWithin cs A₀ (periodTopBudgetDegree C a x.1) (periodTopDim C a x)
        ((periodTopMass C a x)^b) R (enc x.1.input) (U x) := by
    have h := short x
    have lY : Y x ≤ (periodTopMass C a x)^b := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans h))
    have lQ : Q x ≤ (periodTopMass C a x)^b := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans h)))
    have lO : O x ≤ (periodTopMass C a x)^b := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans h))))
    have lZ : Z x ≤ (periodTopMass C a x)^b := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ((le_max_right _ _).trans h))))
    have rn := (run x).mono
      (mul_le_mul' (periodTopClosedFactor_le_quasi C a e x) (Nat.cast_le.2 lY))
      (lQ.trans (Nat.le_add_right _ 3)) lO lZ
    exact ⟨(le_max_left _ _).trans h, { rn with solves := { rn.solves with sure := fun _ _ => trivial } },
      fun q r => onInstanceOf_of_size q (calls x q r) (((run x).asks q r).trans lQ),
      (notes x).mono fun _ hv => hv.trans ((le_max_left _ _).trans ((le_max_right _ _).trans h))⟩
  obtain ⟨F,d,samples⟩ := exists_samples (x := fun x : PeriodTopHighInput => x.1.input) (u := U)
    (t := U) (R := R) Case.feas (fun _ _ _ => id) fun _ _ => le_rfl
  let A := constFor d cs A₀ b
  refine ⟨F,C,a,A,fun x => ⟨(samples cs A₀ b A le_rfl x _ _ _ ⊤ (periodTopMass_ge C a x) (within x)
    (fun _ _ => trivial)).1,calls x,?_⟩⟩
  intro rows out
  have pow : (periodTopMass C a x)^b ≤ (periodTopMass C a x)^A :=
    Nat.pow_le_pow_right (by have := periodTopMass_ge C a x; omega) (by
      unfold A constFor
      have t : 0 < (2*cs+2)*(d+1) := by positivity
      rw [mul_assoc]
      exact (Nat.le_add_right _ 2).trans ((Nat.le_mul_of_pos_right _ t).trans (Nat.le_add_right _ _)))
  exact ⟨(run x).solves.sure rows out, ((within x).runs.out rows out).trans pow⟩

end PrimeFiltration.OneField
