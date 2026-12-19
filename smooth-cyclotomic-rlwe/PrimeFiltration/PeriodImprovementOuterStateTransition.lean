import PrimeFiltration.PeriodImprovementOuterStateSize

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix

theorem periodImprovementIterateScale_le {Θ : ℕ} (hΘ : 1 ≤ Θ) {s : ℚ} (hs : 0 ≤ s) (k : ℕ) :
    periodImprovementIterateScale Θ s k ≤ s :=
  div_le_self hs (one_le_pow₀ (by exact_mod_cast hΘ))

theorem WrittenImprovementOuterState.scale_le {n r p Θ : ℕ}
    {table : Fin n → Fin n → Fin n → ℚ} {T : WrittenCovariance (n := n) (r := r)}
    {a₀ stop : ℚ} {initial c : WrittenNormalizedMajorant n r}
    (hc : WrittenImprovementOuterState p Θ table T a₀ stop initial c)
    (hΘ : 1 ≤ Θ) (hs : 0 ≤ initial.2.2) : c.2.2 ≤ initial.2.2 := by
  rcases hc with eq | ⟨k,_,scale,_⟩
  · subst c; exact le_rfl
  · rw [scale]; exact periodImprovementIterateScale_le hΘ hs _

theorem WrittenImprovementOuterState.next {n r p Θ : ℕ}
    {table : Fin n → Fin n → Fin n → ℚ} {T : WrittenCovariance (n := n) (r := r)}
    {a₀ stop : ℚ} {initial c next : WrittenNormalizedMajorant n r}
    (hc : WrittenImprovementOuterState p Θ table T a₀ stop initial c)
    (decrease : periodImprovementScaleMeasure next.2.2 stop < periodImprovementScaleMeasure c.2.2 stop)
    (scale : next.2.2 = c.2.2/(Θ : ℚ)^2)
    (den : ∀ i j k, (next.2.1 i j k).den ≤ 3 * periodNormalizeGrid p table T
      (writtenImprovementRawScale Θ a₀ c.2.2)) :
    WrittenImprovementOuterState p Θ table T a₀ stop initial next := by
  rcases hc with eq | ⟨k, count, curr, _⟩
  · subst c
    refine Or.inr ⟨0, by omega, ?_, ?_⟩
    · simpa [periodImprovementIterateScale] using scale
    · simpa [periodImprovementIterateScale] using den
  · refine Or.inr ⟨k+1, by omega, ?_, ?_⟩
    · rw [periodImprovementIterateScale_succ, ← curr]; exact scale
    · rw [← curr]; exact den

/-- An outer continuation can only be produced by the improving branch
of a round run above the stopping threshold. -/
theorem writtenImprovementOuterStep_round_out {n r δ : ℕ} {S : Interface} (Θ : ℕ) (target : ℚ)
    (round : WrittenNormalizedMajorant n r → Alg S (Option (WrittenImprovementOutput n r δ)))
    (ans : AllowedAnswers S) {c next : WrittenNormalizedMajorant n r}
    (out : (writtenImprovementOuterStep Θ target round c).Out ans (some (.inl next))) :
    (¬c.2.2 ≤ (Θ : ℚ)^22*target) ∧ (round c).Out ans (some (.inl next)) := by
  unfold writtenImprovementOuterStep at out
  split at out
  · cases Alg.out_pure.1 out
  · rename_i above
    refine ⟨above, ?_⟩
    obtain ⟨o,ho,post⟩ := Alg.out_bind.1 out
    obtain ⟨a,ha,eq⟩ := Option.map_eq_some_iff.1 (Alg.out_pure.1 post).symm
    cases a with
    | inr _ => cases eq
    | inl cp =>
      have same : cp = next := Sum.inl.inj eq
      subst cp
      exact (Option.mem_def.mp ha) ▸ ho

variable {n r u δ g j : ℕ} {hg : g ∈ Set.Ioo 0 δ} {w : AlphaEven hg (2*j) → ℕ}
    [Part3.Apps] [Pow2Rule]

/-- A genuine outer continuation comes from one successful improving
round, hence it also has the same normalization denominator bound. -/
theorem writtenImprovementOuterStep_next (p Θ : ℕ) (cells : List (List ℕ))
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (w a) ≃ SST a.1.nu) (a₀ target : ℚ)
    (pieces : WrittenTableauMajorants n w) (scales : AlphaEven hg (2*j) → ℚ)
    (ans : AllowedAnswers (WrittenImprovementSig n)) {c next : WrittenNormalizedMajorant n r}
    (out : (writtenImprovementOuterStep Θ target (fun z =>
        writtenImprovementRound p Θ cells x e f part a₀ z.2.2 z.1 z.2.1 pieces scales) c).Out
          ans (some (.inl next))) :
    let table := periodMultiplicationTable p (readPeriodCells n cells)
    let T := (writtenWeylLattice table x ((2*j) • ω δ g) e).2
    next.2.2 = c.2.2/(Θ : ℚ)^2 ∧ ∀ i j k, (next.2.1 i j k).den ≤
      3*periodNormalizeGrid p table T (writtenImprovementRawScale Θ a₀ c.2.2) := by
  exact writtenImprovementRound_normalized p Θ cells x e f part a₀ c.2.2 c.1 c.2.1 pieces scales ans
    (writtenImprovementOuterStep_round_out Θ target _ ans out).2

end PrimeFiltration.OneField
