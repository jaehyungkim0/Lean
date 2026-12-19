import PrimeFiltration.PeriodImprovementOuter

namespace PrimeFiltration.OneField

open QL
open scoped ENNReal

variable {n r δ : ℕ} {S : Interface}

private theorem periodImprovementTarget_lt {Θ : ℕ} (large : 2 ≤ Θ) {s target : ℚ}
    (above : ¬s ≤ (Θ : ℚ)^22*target) : target < periodQuadricMass Θ s := by
  have pos : (0 : ℚ) < Θ := by exact_mod_cast (show 0 < Θ by omega)
  apply (lt_div_iff₀ (pow_pos pos 22)).2
  rw [mul_comm]
  exact lt_of_not_ge above

/-- A round's improvement and degree guarantees imply a decreasing outer
step or a terminal result at the requested threshold. -/
theorem writtenImprovementOuterStep_sure (Θ : ℕ) (target : ℚ)
    (round : WrittenNormalizedMajorant n r → Alg S (Option (WrittenImprovementOutput n r δ)))
    (ans : AllowedAnswers S) (Good : WrittenNormalizedMajorant n r → Prop)
    (Flag : ℚ → Submodule ℤ (Fin δ → Fin n → ℚ) → Prop)
    (monoFlag : ∀ {x y Y}, 0 < x → x ≤ y → Flag y Y → Flag x Y)
    (large : 2 ≤ Θ) (tpos : 0 < target)
    (c : WrittenNormalizedMajorant n r) (hc : Good c)
    (cert : ¬c.2.2 ≤ (Θ : ℚ)^22*target →
      (round c).Sure ans (fun out => ∀ (a : WrittenImprovementOutput n r δ), a ∈ out →
        a.elim (fun c' => Good c' ∧ c'.2.2 = c.2.2/(Θ : ℚ)^2) (Flag (periodQuadricMass Θ c.2.2)))) :
    (writtenImprovementOuterStep Θ target round c).Sure ans
      (fun out => ∀ (a : WrittenNormalizedMajorant n r ⊕ WrittenImprovementOutput n r δ), a ∈ out →
        a.elim (fun c' => Good c' ∧
          periodImprovementScaleMeasure c'.2.2 ((Θ : ℚ)^22*target) <
            periodImprovementScaleMeasure c.2.2 ((Θ : ℚ)^22*target))
          (Sum.elim (fun c' => Good c' ∧ c'.2.2 ≤ (Θ : ℚ)^22*target) (Flag target))) := by
  classical
  unfold writtenImprovementOuterStep
  split
  · rename_i threshold
    intro o h a ha
    have eq := (Alg.out_pure.1 h).symm.trans (Option.mem_def.mp ha)
    have same := Option.some.inj eq
    subst a
    exact ⟨hc,threshold⟩
  · rename_i above
    intro o h a ha
    obtain ⟨res,accepted,post⟩ := Alg.out_bind.1 h
    have eq := (Alg.out_pure.1 post).symm.trans (Option.mem_def.mp ha)
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.1 eq
    have good := cert above res accepted b (Option.mem_def.2 hb)
    cases b with
    | inl c' =>
      have t : 0 < (Θ : ℚ)^22*target := by
        have hp : (0 : ℚ) < Θ := by exact_mod_cast (show 0 < Θ by omega)
        positivity
      refine ⟨good.1,?_⟩
      rw [good.2]
      exact periodImprovementScaleMeasure_lt t (lt_of_not_ge above) large
    | inr Y =>
      exact monoFlag tpos (periodImprovementTarget_lt large above).le good

theorem writtenImprovementOuterStep_prob (Θ : ℕ) (target : ℚ)
    (round : WrittenNormalizedMajorant n r → Alg S (Option (WrittenImprovementOutput n r δ)))
    (laws : Laws S) (c : WrittenNormalizedMajorant n r) (ε : ℝ≥0∞)
    (prob : ¬c.2.2 ≤ (Θ : ℚ)^22*target → (round c).prob laws (· = none) ≤ ε) :
    (writtenImprovementOuterStep Θ target round c).prob laws (· = none) ≤ ε := by
  classical
  unfold writtenImprovementOuterStep
  split
  · simp
  · rename_i above
    let f : WrittenImprovementOutput n r δ → WrittenNormalizedMajorant n r ⊕ WrittenImprovementOutput n r δ :=
      Sum.elim Sum.inl (fun Y => .inr (.inr Y))
    change (round c).prob laws (fun o => o.map f = none) ≤ ε
    refine (Alg.prob_mono (ans := laws.ans) (Q := (· = none)) ?_).trans (prob above)
    intro o _ h
    cases o with
    | none => rfl
    | some a => contradiction

end PrimeFiltration.OneField
