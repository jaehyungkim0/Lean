/-
The bounded execution and Markov argument are adapted from QL/P01/Zero/Total/End.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0. SPDX-License-Identifier: Apache-2.0
-/
import PrimeFiltration.PeriodTopPhysicalTime
import PrimeFiltration.PeriodSamplerOutput
import QL.P01.Zero.Total.Time
import QL.P01.Zero.Trusted.Self

namespace PrimeFiltration.OneField

open QL QL.P01 QL.ModuleLattices QL.Sampler Crypto QL.Alg
open scoped ENNReal

abbrev PeriodFiltrationRows := List (List (List ℤ))

noncomputable def periodTopStopped (e₀ : ℕ × ℕ) (e : ℕ) (F : Tape.Source)
    (C a : ℕ) (c : ℕ × ℕ) (x : PeriodTopInstance) : Alg Programs (Option PeriodFiltrationRows) :=
  let R := budgetTime c (periodTopBudgetDegree C a x) 1 (periodTopWords x)
  (total e₀ e R F.oracle x.input (2*R)).andThen fun r => .pure (Common.said r.1)

variable {A₀ A₁ : Prog Empty Empty} {t₀ t₁ u}

theorem periodWp_either (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : Coins u) :
    ∀ q f, (either (either t₀ t₁) u q).wp (runLaws.fn 0) 0 f ≤ (programLaws A₀ A₁).fn 0 q f := by
  have executes {A t} (run : Runner A t) (q f) :
      (t q).wp (runLaws.fn 0) 0 f ≤ ⨆ μ ∈ {μ | q.IsLaw A μ}, ∑' a, μ a * f a :=
    have ⟨μ, law, isLaw⟩ := run.law q
    (law.wp f).trans_le (le_iSup₂_of_le μ isLaw le_rfl)
  rintro ((q | q) | n) f
  exacts [(executes run₀ q f).trans le_add_self, (executes run₁ q f).trans le_add_self, coins.refines.wp n trivial f]

theorem periodSure_either (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) :
    ∀ q, (either (either t₀ t₁) u q).Sure runLaws.ans ((programLaws A₀ A₁).ans q) := by
  have executes {A t} (run : Runner A t) (q) : (t q).Sure runLaws.ans fun a => ∃ μ, q.IsLaw A μ ∧ μ a ≠ 0 :=
    have ⟨μ, law, isLaw⟩ := run.law q
    fun a out => ⟨μ, isLaw, law.sure a out⟩
  rintro ((q | q) | n)
  exacts [executes run₀ q, executes run₁ q, fun a _ => ⟨_, rfl, PMF.mem_support_uniformOfFintype (α := Fin n → Bool) a⟩]

set_option maxHeartbeats 3600000 in
theorem periodTopStopped_prompt {e₀ e F C a c} (classical : F.oracle.Classical)
    (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : Coins u) :
    Long.Prompt (periodTopPhysicalCtx C a) fun x =>
      (periodTopStopped e₀ e F C a c x).subst (either (either t₀ t₁) u) := by
  let Γ := periodTopPhysicalCtx C a
  have given : Poly Γ fun x => x.input := ⟨.inp, PBd.two_of_two⟩
  have changeCtx : Γ.Le periodTopGiven id := .of_sz .inp PBd.two_of_two
  have n := (periodTopBudgetDegree_poly C a).le changeCtx
  have bits : PolyU Γ fun x => 64*periodTopWords x := given.un_wordBits
  have bound := un_budgetTime c (n.budgetExp (Poly.const 1)) PBd.one_of_two bits
  have run := prompt_total (e₀ := e₀) (e := e) classical given bound ((Poly.un_const 2).un_mul bound) run₀ run₁ coins
  have output : PolyDec Γ (fun _ => PeriodFiltrationRows) := .list (.list (.list .int))
  refine (run.map (f := fun _ o => o.bind fun r => (Common.said r.1 : Option PeriodFiltrationRows))
    (.option_bind .var (ProgramTable.poly_said output.weaken⁺ bound.weaken⁺ Poly.var.fst))).congr fun _ =>
      congrArg (Alg.bind _) (funext ?_)
  rintro (_ | _) <;> rfl

set_option maxHeartbeats 3600000 in
theorem periodTopStopped_noError {e₀ e F C a c ct Aux} {A : ℕ}
    (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : Coins u)
    (formats : Formats e₀ e ct A₀ A₁ Aux) (x : PeriodTopHighInput)
    (samples : Part3.Samples F.oracle (wordCs e) x.1.input (x.1.closedHigher x.2) ⊤ (periodTopDim C a x)
      ((periodTopMass C a x)^A)
      (2 ^ ((A:ℝ)*Real.log (2*(periodTopBudgetDegree C a x.1:ℝ))^2) * (periodTopMass C a x)^A))
    (calls : (x.1.closedHigher x.2).Asks (baseAns (2*wordCs e)) (OnInstance (periodTopDim C a x)))
    (correct : (x.1.closedHigher x.2).Sure (baseAns (2*wordCs e))
      (fun rows => IsFiltrationOver x.1.basis x.1.input.lattice x.1.lattice rows ∧
        leafCount rows ≤ (periodTopMass C a x)^A))
    (bounds :
      let R := budgetTime c (periodTopBudgetDegree C a x.1) 1 (periodTopWords x.1)
      let need := needBound e₀ ct (periodTopDim C a x) ((periodTopMass C a x)^A)
      need ≤ R ∧ (2*need+3)*periodTopNaturalSteps C a A x ≤ R ∧ 2*(periodTopMass C a x)^A+1 ≤ R) :
    NoError ((periodTopStopped e₀ e F C a c x.1).subst (either (either t₀ t₁) u))
      (IsFiltrationOver x.1.basis x.1.input.lattice x.1.lattice) := by
  let R := budgetTime c (periodTopBudgetDegree C a x.1) 1 (periodTopWords x.1)
  let N := 2*R
  let t := total e₀ e R F.oracle x.1.input N
  have sure : t.Sure (programLaws A₀ A₁).ans
      (∀ r ∈ ·, ∃ y : PeriodFiltrationRows, Says r.1 y ∧ IsFiltrationOver x.1.basis x.1.input.lattice x.1.lattice y) := by
    refine (sure_total_bounded samples calls).mono fun _ good r hr => ?_
    obtain ⟨rows,out,spelling⟩ := good r hr
    have yes := correct rows out
    have printed : bitSize rows + 1 = 2*leafCount rows := length_bitsOf rows
    have width : 2*(periodTopMass C a x)^A+1 ≤ R := bounds.2.2
    exact ⟨rows,spelling (by omega),yes.1⟩
  have mean : t.wp ((programLaws A₀ A₁).fn 0) 0 (·.elim (N+1) fun r => (N-r.2 : ℕ)) ≤ R := by
    refine le_trans (le_of_eq (congrArg _ (funext ?_))) ((expected_total samples formats
      (periodTopExpected_le_steps C a A x) le_rfl bounds.1).trans (Nat.cast_le.2 bounds.2.1))
    rintro (_ | _) <;> simp [Machine.spent]
  have half := prob_le_half (P := (· = none)) mean (show 2*R ≤ N from le_rfl) (by rintro _ - rfl; rfl)
  refine ⟨.subst_asked ?_ fun q _ => periodSure_either run₀ run₁ q,
    (prob_subst_le fun q _ => periodWp_either run₀ run₁ coins q).trans
      (le_trans (wp_mono (t := t) (Laws.good ..) ?_) half)⟩
  · rintro _ ⟨_ | r, out, rfl⟩ y said
    · cases said
    obtain ⟨z,spelt,h⟩ := sure _ out r rfl
    exact Option.some.inj ((Common.said_eq_some.2 spelt).symm.trans said) ▸ h
  · rintro (_ | r) out
    · exact (ite_eq_left rfl).trans_le (ite_eq_left rfl).ge
    obtain ⟨z,spelt,-⟩ := sure _ out r rfl
    have read : (Common.said r.1 : Option PeriodFiltrationRows) ≠ none :=
      Common.said_eq_some.2 spelt ▸ nofun
    exact (ite_eq_right read).trans_le zero_le

end PrimeFiltration.OneField
