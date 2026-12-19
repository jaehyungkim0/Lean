import QL.Text.Alg.Loops.Attempts

namespace PrimeFiltration.OneField

open QL
open scoped ENNReal

variable {S : Interface} {σ α : Type}

noncomputable def periodBoundedRankBody (attempts : ℕ) (step : σ → Alg S (Option (σ ⊕ α)))
    (s : σ) : Alg S (σ ⊕ Option α) :=
  (Alg.tries attempts (step s)).bind fun o =>
    pure (o.elim (.inr none) (Sum.elim Sum.inl (fun a => .inr (some a))))

/-- Run a bounded batch of attempts for each strict descent before
continuing with the smaller state. -/
noncomputable def periodBoundedRankDescent (attempts : ℕ) (step : σ → Alg S (Option (σ ⊕ α)))
    (s : σ) : Alg S (Option α) :=
  Alg.loop (periodBoundedRankBody attempts step) s

theorem periodBoundedRankBody_continue {step : σ → Alg S (Option (σ ⊕ α))} {attempts : ℕ}
    {ans : AllowedAnswers S} {s t : σ}
    (h : (periodBoundedRankBody attempts step s).Out ans (.inl t)) :
    (step s).Out ans (some (.inl t)) := by
  obtain ⟨o, ho, rest⟩ := Alg.out_bind.1 h
  have eq := Alg.out_pure.1 rest
  cases o with
  | none => cases eq
  | some z =>
    cases z with
    | inl a =>
      have h := Sum.inl.inj eq
      exact Alg.out_tries (h.symm ▸ ho)
    | inr a => cases eq

theorem periodBoundedRankDescent_sure (attempts : ℕ) (step : σ → Alg S (Option (σ ⊕ α)))
    (ans : AllowedAnswers S) (Invar : σ → Prop) (Goal : α → Prop)
    (valid : ∀ s, Invar s → (step s).Sure ans (fun o => ∀ z ∈ o, z.elim Invar Goal))
    (s : σ) (init : Invar s) :
    (periodBoundedRankDescent attempts step s).Sure ans (fun o => ∀ z ∈ o, Goal z) := by
  intro o run a ha
  obtain ⟨t, reach, fin⟩ := Alg.out_loop.1 run
  have state := reach.inv init fun s t inv pass =>
    valid s inv _ (periodBoundedRankBody_continue pass) (.inl t) rfl
  obtain ⟨res, hres, rest⟩ := Alg.out_bind.1 fin
  have eq := Alg.out_pure.1 rest
  cases res with
  | none =>
    have h := Sum.inr.inj eq
    simp [h] at ha
  | some z =>
    cases z with
    | inl t => cases eq
    | inr b =>
      have h := Sum.inr.inj eq
      have e : b = a := Option.some.inj (h.symm.trans (Option.mem_def.mp ha))
      exact e ▸ valid t state _ (Alg.out_tries hres) (.inr b) rfl

theorem periodBoundedRankDescent_prob (attempts : ℕ) (step : σ → Alg S (Option (σ ⊕ α)))
    (laws : Laws S) (Invar : σ → Prop) (measure : σ → ℕ) (ε : ℝ≥0∞)
    (valid : ∀ s, Invar s → (step s).Sure laws.ans (fun o =>
      ∀ z ∈ o, z.elim (fun t => Invar t ∧ measure t < measure s) (fun _ => True)))
    (success : ∀ s, Invar s → (step s).prob laws (· = none) ≤ ε)
    (s : σ) (init : Invar s) :
    (periodBoundedRankDescent attempts step s).prob laws (· = none) ≤
      (measure s+1 : ℝ≥0∞)*ε^attempts := by
  classical
  have body (s : σ) (inv : Invar s) :
      (periodBoundedRankBody attempts step s).prob laws
        (fun z => ¬z.elim (fun t => Invar t ∧ measure t < measure s) (fun o => o ≠ none)) ≤ ε^attempts := by
    change (Alg.tries attempts (step s)).prob laws
      (fun o : Option (σ ⊕ α) => ¬(o.elim (.inr none)
        (Sum.elim Sum.inl (fun a => .inr (some a)))).elim
        (fun t => Invar t ∧ measure t < measure s) (fun o => o ≠ none)) ≤ _
    refine (Alg.prob_mono (ans := laws.ans) (Q := (· = none)) ?_).trans (Alg.prob_tries (success s inv))
    rintro (_ | z) out bad
    · rfl
    · cases z with
      | inl t => exact (bad (valid s inv _ (Alg.out_tries out) (.inl t) rfl)).elim
      | inr a => exact (bad (Option.some_ne_none _)).elim
  have result := Alg.prob_loop_le (P := fun o : Option α => o ≠ none)
    (E := laws.fn 0) (b := periodBoundedRankBody attempts step) Invar measure init body
  simpa only [not_not, periodBoundedRankDescent] using result

end PrimeFiltration.OneField
