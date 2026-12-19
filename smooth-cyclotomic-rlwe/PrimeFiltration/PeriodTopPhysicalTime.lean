/-
The numerical bounds for the sampler are adapted from QL/P01/Zero/Total/End.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0. SPDX-License-Identifier: Apache-2.0
-/
import PrimeFiltration.PeriodTopSamples
import QL.P01.Zero.Total.End

namespace PrimeFiltration.OneField

open QL QL.P01 QL.ModuleLattices QL.Sampler Crypto Real

abbrev periodTopWords (x : PeriodTopInstance) : ℕ := (wordsOf x.input).length

theorem periodTopWords_pos (x : PeriodTopInstance) : 1 ≤ periodTopWords x :=
  (gives_wordsOf x.input).begins.pos

theorem periodTopWrittenBits_le (x : PeriodTopInstance) : 1+leafCount x.input ≤ 64*periodTopWords x := by
  have size := length_bitsOf x.input
  have encSize : bitSize x.input ≤ 64 * periodTopWords x :=
    (gives_wordsOf x.input).2.length_le.trans_eq List.length_ofFn
  have pp : 2 ≤ leafCount x.input := x.prime.two_le.trans (periodTopInput_conductor_le_size x)
  change (bitsOf x.input).length ≤ _ at encSize
  omega

theorem periodTopDegree_pos (C a : ℕ) (x : PeriodTopInstance) :
    1 ≤ periodTopBudgetDegree C a x := Nat.one_le_two_pow

theorem periodTopBudgetStar (C a : ℕ) (x : PeriodTopHighInput) :
    periodTopBudgetDegree C a x.1 ^ 2 ≤ samplingRank 2 (periodTopBudgetDegree C a x.1) 1 := by
  rw [periodTopBudgetDegree_eq C a x,mStar_two_pow,← pow_mul]
  apply Nat.pow_le_pow_right two_pos
  simp
  omega

noncomputable abbrev periodTopPhysicalCtx (C a : ℕ) : Ctx :=
  budgeted (periodTopBudgetDegree C a) (fun _ => 1) (fun x : PeriodTopInstance => enc x.input)

noncomputable abbrev periodTopPhysicalHighCtx (C a : ℕ) : Ctx :=
  (periodTopPhysicalCtx C a).sub (fun x => 2 ≤ x.input.rank)

noncomputable abbrev periodTopNaturalSteps (C a A : ℕ) (x : PeriodTopHighInput) : ℕ :=
  budget (periodTopBudgetDegree C a x.1) 1 ^ (16*A) * (periodTopMass C a x)^A

theorem periodTopExpected_le_steps (C a A : ℕ) (x : PeriodTopHighInput) :
    (2:ℝ) ^ ((A:ℝ)*log (2*(periodTopBudgetDegree C a x.1:ℝ))^2) * (periodTopMass C a x)^A ≤
      periodTopNaturalSteps C a A x := by
  let n := periodTopBudgetDegree C a x.1
  have pos := periodTopDegree_pos C a x.1
  have degree := (le_log_mStar (C := 2) pos (by decide : 1 ≤ (1:ℕ)) le_rfl).1
  have positive : 0 ≤ log (2*(n:ℝ)) := (log_nonneg one_le_two).trans (log_two_le_log_two_mul pos)
  have q : (2:ℝ) ^ ((A:ℝ)*log (2*(n:ℝ))^2) ≤ (budget n 1 ^ (16*A) : ℕ) := by
    refine le_trans ?_ (le_budget_pow (C := 2) (k := 1) pos A.cast_nonneg
      (by push_cast; nlinarith [A.cast_nonneg (α := ℝ)]))
    gcongr
    exact one_le_two
  simpa only [periodTopNaturalSteps,Nat.cast_mul,Nat.cast_pow] using
    mul_le_mul_of_nonneg_right q (show (0:ℝ) ≤ ((periodTopMass C a x:ℕ):ℝ)^A by positivity)

theorem periodSamplerCeil_le (CT c β : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ⌈IntLat.TT CT (samplingRank 2 n 1) ((samplingRank 2 n 1 * β)^c)⌉₊ ≤
      budget n 1 ^ (76+6*(c*CT)) * β^(c*CT) := by
  rw [Nat.ceil_le,Nat.cast_mul,Nat.cast_pow β]
  refine (time_call_le 2 CT c β hn (by decide : 1 ≤ (1:ℕ))).trans ?_
  exact mul_le_mul_of_nonneg_right
    (le_budget_pow (C := 2) (k := 1) hn (by positivity) (by
      push_cast
      nlinarith only [show (0:ℝ) ≤ (c:ℝ)*CT by positivity])) (by positivity)

private theorem periodTopStar_pbd (C a : ℕ) :
    PBd (periodTopPhysicalHighCtx C a)
      (fun x => samplingRank 2 (periodTopBudgetDegree C a x.1) 1) := by
  refine (pbd_budgeted (n := periodTopBudgetDegree C a) (k := fun _ => 1)
    (x := fun x : PeriodTopInstance => enc x.input)).weakenSub.of_le ?_
  intro x
  rw [periodTopBudgetDegree_eq C a x,mStar_two_pow,budget,Nat.log2_two_pow]
  apply Nat.pow_le_pow_right two_pos
  simp
  nlinarith

private theorem periodTopUnits_pbd (C a : ℕ) :
    PBd (periodTopPhysicalHighCtx C a)
      (fun x => units (samplingRank 2 (periodTopBudgetDegree C a x.1) 1)) := by
  let Γ := periodTopPhysicalHighCtx C a
  have B : PBd Γ fun x => budget (periodTopBudgetDegree C a x.1) 1 := PBd.one_of_two.weakenSub
  refine (B.pow 32850).of_le fun x => ?_
  let n := periodTopBudgetDegree C a x.1
  have square := le_budget_pow (C := 2) (C' := 10) (c := 44) (k := 1)
    (periodTopDegree_pos C a x.1) (by norm_num) (by norm_num)
  have upper := units_le_rpow (samplingRank 2 n 1)
  rw [rpow_add two_pos, rpow_ofNat] at upper
  rw [show (32850:ℕ) = 44+32806 by decide,pow_add, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow _ 32806]
  exact upper.trans (mul_le_mul square (pow_le_pow_left₀ zero_le_two
    (by have t := le_budget (n := n) (k := 1) le_rfl; exact_mod_cast (by omega : 2 ≤ budget n 1)) _)
    (by positivity) (by positivity))

set_option maxHeartbeats 5000000 in
theorem periodTopPhysicalTime (e₀ : ℕ × ℕ) (C a A ct : ℕ) :
    ∃ᵈ c : ℕ × ℕ, ∀ x : PeriodTopHighInput,
      let n := periodTopBudgetDegree C a x.1
      let X := periodTopMass C a x
      let need := needBound e₀ ct (periodTopDim C a x) (X^A)
      let R := budgetTime c n 1 (periodTopWords x.1)
      need ≤ R ∧ (2*need+3)*periodTopNaturalSteps C a A x ≤ R ∧ 2*X^A+1 ≤ R := by
  let n (x : PeriodTopHighInput) := periodTopBudgetDegree C a x.1
  let Γ : Ctx := .two PeriodTopHighInput (fun x => enc x.1.input) (fun x => budget (n x) 1)
    (fun x => periodTopWords x.1)
  have hX : PBd Γ fun x => budget (n x) 1 := PBd.one_of_two
  have bits : PBd Γ fun x => 64*periodTopWords x.1 := (PBd.const 64).mul PBd.two_of_two
  have baseLink : Γ.Le (periodTopPhysicalCtx C a) Subtype.val :=
    Ctx.Le.of_two .inp hX (bits.of_le fun x => (Nat.le_add_left _ _).trans (periodTopWrittenBits_le x.1))
  have link : Γ.Le (periodTopPhysicalHighCtx C a) id := baseLink.toSub fun x => x.2
  have hstar := (periodTopStar_pbd C a).le link
  have unitsStar := (periodTopUnits_pbd C a).le link
  let star x := samplingRank 2 (n x) 1
  let b x := (periodTopMass C a x)^A
  have dim x : periodTopDim C a x ≤ star x := by
    have W : periodTopClosedRoom C a x ≤ n x := by
      dsimp only [n]
      rw [periodTopBudgetDegree_eq C a x]
      exact (Nat.lt_size_self _).le
    exact (periodTopSamplingDim_le C a x).trans ((Nat.pow_le_pow_left W _).trans (periodTopBudgetStar C a x))
  have Nle (x : PeriodTopHighInput) : n x ≤ star x :=
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (n x)).trans (periodTopBudgetStar C a x)
  have mass x : periodTopMass C a x ≤ star x*(64*periodTopWords x.1) :=
    Nat.mul_le_mul (Nle x)
      (periodTopWrittenBits_le x.1)
  have hb : PBd Γ b := ((hstar.mul bits).pow A).of_le fun x => Nat.pow_le_pow_left (mass x) _
  have tt : PBd Γ fun x => ⌈IntLat.TT ct (periodTopDim C a x) ((8 * b x)^3)⌉₊ := by
    refine ((hX.pow (76+6*((3*A+2)*ct))).mul (bits.pow ((3*A+2)*ct))).of_le fun x => ?_
    let m := star x*(64*periodTopWords x.1)
    have m64 : 64 ≤ m := by
      have h : 1 ≤ star x := (periodTopDegree_pos C a x.1).trans (Nle x)
      exact (Nat.le_mul_of_pos_right 64 (periodTopWords_pos x.1)).trans (Nat.le_mul_of_pos_left _ h)
    have written : (8*b x)^3 ≤ m^(3*A+2) := by
      have small := Nat.pow_le_pow_left (mass x) A
      refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 small) 3).trans ?_
      rw [mul_pow,← pow_mul,mul_comm A 3,pow_add,mul_comm]
      exact Nat.mul_le_mul_left _ ((by norm_num : 8^3 ≤ (64:ℕ)^2).trans (Nat.pow_le_pow_left m64 2))
    exact (Nat.ceil_mono (IntLat.TT_mono ct (dim x) written)).trans
      (periodSamplerCeil_le ct _ _ (periodTopDegree_pos C a x.1))
  have stored : PBd Γ fun x => stepsOf e₀.2 (b x) * units (periodTopDim C a x)^e₀.1 :=
    (((PBd.const 8).mul hb).pow (3*e₀.2)).mul
      ((unitsStar.of_le fun x => units_mono (dim x)).pow e₀.1)
  have need : PBd Γ fun x => needBound e₀ ct (periodTopDim C a x) (b x) :=
    (tt.max stored).add (.const 1)
  have total := (((PBd.const 2).mul need).add (.const 3)).mul ((hX.pow (16*A)).mul hb)
  obtain ⟨c,cap⟩ := (need.max (total.max (((PBd.const 2).mul hb).add (.const 1)))).exists_pow_mul
    (fun _ => le_budget (by decide : 1 ≤ (1:ℕ))) (fun x => periodTopWords_pos x.1)
  exact ⟨c,fun x => ⟨(le_max_left _ _).trans (cap x),
    (le_max_left _ _).trans ((le_max_right _ _).trans (cap x)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (cap x))⟩⟩

end PrimeFiltration.OneField
