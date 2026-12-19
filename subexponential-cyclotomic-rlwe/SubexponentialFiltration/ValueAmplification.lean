import SubexponentialFiltration.ValueGrid

namespace SubexponentialFiltration

open QL
open scoped ENNReal

def mergeValue (a b : Option ℚ) : Option ℚ :=
  match a,b with
  | none,b => b
  | a,none => a
  | some a,some b => some (min a b)

def ValueUpper (u : ℝ) (o : Option ℚ) : Prop :=
  ∀ a ∈ o, 0 < a ∧ u ≤ Real.log (a : ℝ)/2

def ValueAccurate (n : ℕ) (u : ℝ) (o : Option ℚ) : Prop :=
  ∃ a ∈ o, CertifiedValue n u a

theorem mergeValue_upper {u : ℝ} {a b : Option ℚ}
    (ha : ValueUpper u a) (hb : ValueUpper u b) : ValueUpper u (mergeValue a b) := by
  cases a <;> cases b <;> try assumption
  rename_i a b
  by_cases le : a ≤ b
  · simpa only [mergeValue,min_eq_left le] using ha
  · simpa only [mergeValue,min_eq_right (le_of_not_ge le)] using hb

theorem mergeValue_accurate {n : ℕ} {u : ℝ} {a b : Option ℚ}
    (ha : ValueUpper u a) (hb : ValueUpper u b)
    (accurate : ValueAccurate n u a ∨ ValueAccurate n u b) :
    ValueAccurate n u (mergeValue a b) := by
  cases a with
  | none => exact accurate.resolve_left (by simp [ValueAccurate])
  | some a =>
    cases b with
    | none => exact accurate.resolve_right (by simp [ValueAccurate])
    | some b =>
      have ea : 0 < a := (ha a rfl).1
      have eb : 0 < b := (hb b rfl).1
      have eab : 0 < min a b := lt_min ea eb
      refine ⟨min a b,rfl,eab,(mergeValue_upper ha hb _ rfl).2,?_⟩
      obtain ⟨c,hc,good⟩ | ⟨c,hc,good⟩ := accurate
      · have eq : a = c := by simpa using hc
        subst c
        exact (div_le_div_of_nonneg_right
          (Real.log_le_log (Rat.cast_pos.mpr eab) (Rat.cast_le.mpr (min_le_left a b))) (by norm_num)).trans good.2.2
      · have eq : b = c := by simpa using hc
        subst c
        exact (div_le_div_of_nonneg_right
          (Real.log_le_log (Rat.cast_pos.mpr eab) (Rat.cast_le.mpr (min_le_right a b))) (by norm_num)).trans good.2.2

/-- Retain the smallest returned upper estimate, ignoring missing
values. The program uses the same trials for every outcome. -/
noncomputable def amplifyValue {S : Interface} (trial : Alg S (Option ℚ)) : ℕ → Alg S (Option ℚ)
  | 0 => pure none
  | j+1 => trial.bind fun a => (amplifyValue trial j).bind fun b => Alg.step [] (mergeValue a b)

theorem amplifyValue_spec {S : Interface} {L : Laws S} {trial : Alg S (Option ℚ)}
    {n : ℕ} {u : ℝ} {eps : ℝ≥0∞}
    (sound : trial.Sure L.ans (ValueUpper u)) (prob : trial.prob L (fun o => ¬ ValueAccurate n u o) ≤ eps)
    (j : ℕ) :
    (amplifyValue trial j).Sure L.ans (ValueUpper u) ∧
      (amplifyValue trial j).prob L (fun o => ¬ ValueAccurate n u o) ≤ eps^j := by
  induction j with
  | zero =>
    refine ⟨?_,Alg.prob_le_one.trans_eq (pow_zero _).symm⟩
    exact Alg.Sure.pure (by simp [ValueUpper])
  | succ j ih =>
    rw [amplifyValue]
    constructor
    · refine Alg.Sure.bind sound fun a ha => Alg.Sure.bind ih.1 fun b hb => ?_
      apply Alg.Sure.step
      exact mergeValue_upper ha hb
    · rw [pow_succ']
      refine Alg.prob_bind_le_mul (E := L.fn 0) (ans := L.ans) prob ?_ ?_
      · intro a trace _
        change ((amplifyValue trial j).bind fun b => Alg.step [] (mergeValue a b)).prob L
          (fun o => ¬ValueAccurate n u o) ≤ _
        rw [Alg.prob_bind_step]
        refine (Alg.prob_mono (ans := L.ans) ?_).trans ih.2
        intro b out bad good
        exact bad (mergeValue_accurate (sound _ trace) (ih.1 _ out) (.inr good))
      · intro a trace good
        refine Alg.Sure.bind ih.1 fun b hb => ?_
        apply Alg.Sure.step
        exact not_not.mpr (mergeValue_accurate (sound _ trace) hb (.inl (not_not.mp good)))

end SubexponentialFiltration
