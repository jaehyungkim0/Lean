import PrimeFiltration.PeriodTopCutoff

namespace PrimeFiltration

open QL QL.P01 QL.ModuleLattices QL.Sampler Crypto QL.Alg OneField
open scoped ENNReal

/-- Decode only the rows reported by a completed run of the physical interpreter. -/
noncomputable def smoothFiltrationStopped {Input : Type} [Enc Input]
    (e₀ : ℕ × ℕ) (e : ℕ) (F : Tape.Source) (R : ℕ) (x : Input) :
    Alg Programs (Option PeriodFiltrationRows) :=
  (total e₀ e R F.oracle x (2*R)).andThen fun r => .pure (Common.said r.1)

variable {A₀ A₁ : Prog Empty Empty} {t₀ t₁ u}

set_option maxHeartbeats 3600000 in
theorem smoothFiltrationStopped_prompt {Γ : Ctx} {Input : Type} [Enc Input]
    {x : Γ.ι → Input} {R : Γ.ι → ℕ} {e₀ e F} (classical : F.oracle.Classical)
    (given : Poly Γ x) (bound : PolyU Γ R)
    (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : Coins u) :
    Long.Prompt Γ fun i => (smoothFiltrationStopped e₀ e F (R i) (x i)).subst (either (either t₀ t₁) u) := by
  have run := prompt_total (e₀ := e₀) (e := e) classical given bound ((Poly.un_const 2).un_mul bound) run₀ run₁ coins
  have output : PolyDec Γ (fun _ => PeriodFiltrationRows) := .list (.list (.list .int))
  refine (run.map (f := fun _ o => o.bind fun r => (Common.said r.1 : Option PeriodFiltrationRows))
    (.option_bind .var (ProgramTable.poly_said output.weaken⁺ bound.weaken⁺ Poly.var.fst))).congr fun _ =>
      congrArg (Alg.bind _) (funext ?_)
  rintro (_ | _) <;> rfl

set_option maxHeartbeats 3600000 in
theorem smoothFiltrationStopped_noError {Input : Type} [Enc Input] {x : Input}
    {t : Alg SamplingAndCoins PeriodFiltrationRows} {P : PeriodFiltrationRows → Prop}
    {e₀ e F ct Aux D width R} {T : ℕ} {E : ℝ}
    (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : Coins u)
    (formats : Formats e₀ e ct A₀ A₁ Aux)
    (samples : Part3.Samples F.oracle (wordCs e) x t ⊤ D width E)
    (calls : t.Asks (baseAns (2*wordCs e)) (OnInstance D))
    (correct : t.Sure (baseAns (2*wordCs e)) (fun rows => P rows ∧ leafCount rows ≤ width))
    (steps : E ≤ (T : ℝ)) (need : needBound e₀ ct D width ≤ R)
    (time : (2*needBound e₀ ct D width+3)*T ≤ R) (output : 2*width+1 ≤ R) :
    NoError ((smoothFiltrationStopped e₀ e F R x).subst (either (either t₀ t₁) u)) P := by
  let N := 2*R
  let run := total e₀ e R F.oracle x N
  have sure : run.Sure (programLaws A₀ A₁).ans
      (∀ r ∈ ·, ∃ y : PeriodFiltrationRows, Says r.1 y ∧ P y) := by
    refine (sure_total_bounded samples calls).mono fun _ good r hr => ?_
    obtain ⟨rows,out,spelling⟩ := good r hr
    have yes := correct rows out
    have printed : bitSize rows + 1 = 2*leafCount rows := length_bitsOf rows
    exact ⟨rows,spelling (by omega),yes.1⟩
  have mean : run.wp ((programLaws A₀ A₁).fn 0) 0 (·.elim (N+1) fun r => (N-r.2 : ℕ)) ≤ R := by
    refine le_trans (le_of_eq (congrArg _ (funext ?_))) ((expected_total samples formats
      steps le_rfl need).trans (Nat.cast_le.2 time))
    rintro (_ | _) <;> simp [Machine.spent]
  have half := prob_le_half (P := (· = none)) mean (show 2*R ≤ N from le_rfl) (by rintro _ - rfl; rfl)
  refine ⟨.subst_asked ?_ fun q _ => periodSure_either run₀ run₁ q,
    (prob_subst_le fun q _ => periodWp_either run₀ run₁ coins q).trans
      (le_trans (wp_mono (t := run) (Laws.good ..) ?_) half)⟩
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

end PrimeFiltration
