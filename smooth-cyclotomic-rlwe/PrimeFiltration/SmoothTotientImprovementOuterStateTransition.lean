import PrimeFiltration.SmoothTotientImprovementOuterStateSize
import PrimeFiltration.SmoothTotientImprovementOuterTransition
import PrimeFiltration.PeriodImprovementOuterStateTransition

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square Matrix OneField

theorem SmoothTotientImprovementOuterState.scale_le {n r p Θ : ℕ}
    {table : Fin n → Fin n → Fin n → ℚ} {T : WrittenCovariance (n := n) (r := r)}
    {a₀ stop : ℚ} {initial c : WrittenNormalizedMajorant n r}
    (hc : SmoothTotientImprovementOuterState p Θ table T a₀ stop initial c)
    (hΘ : 1 ≤ Θ) (hs : 0 ≤ initial.2.2) : c.2.2 ≤ initial.2.2 := by
  rcases hc with eq | ⟨k,_,scale,_⟩
  · subst c; exact le_rfl
  · rw [scale]; exact periodImprovementIterateScale_le hΘ hs _

theorem SmoothTotientImprovementOuterState.next {n r p Θ : ℕ}
    {table : Fin n → Fin n → Fin n → ℚ} {T : WrittenCovariance (n := n) (r := r)}
    {a₀ stop : ℚ} {initial c next : WrittenNormalizedMajorant n r}
    (hc : SmoothTotientImprovementOuterState p Θ table T a₀ stop initial c)
    (decrease : periodImprovementScaleMeasure next.2.2 stop < periodImprovementScaleMeasure c.2.2 stop)
    (scale : next.2.2 = c.2.2/(Θ : ℚ)^2)
    (den : ∀ i j k, (next.2.1 i j k).den ≤ 3 * tableNormalizeGrid p table T
      (writtenImprovementRawScale Θ a₀ c.2.2)) :
    SmoothTotientImprovementOuterState p Θ table T a₀ stop initial next := by
  rcases hc with eq | ⟨k, count, curr, _⟩
  · subst c
    refine Or.inr ⟨0, by omega, ?_, ?_⟩
    · simpa [periodImprovementIterateScale] using scale
    · simpa [periodImprovementIterateScale] using den
  · refine Or.inr ⟨k+1, by omega, ?_, ?_⟩
    · rw [periodImprovementIterateScale_succ, ← curr]; exact scale
    · rw [← curr]; exact den

variable {n r u δ g j : ℕ} {hg : g ∈ Set.Ioo 0 δ} {w : AlphaEven hg (2*j) → ℕ}
    [Part3.Apps] [Pow2Rule]

/-- A genuine outer continuation comes from one successful improving
round, hence it also has the same normalization denominator bound. -/
theorem smoothImprovementOuterStep_next (p Θ : ℕ) [NeZero p] {N : ℕ} (D : Matrix (Fin N) (Fin n) ℚ)
    (table : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n δ) (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (w a) ≃ SST a.1.nu) (a₀ target : ℚ)
    (pieces : WrittenTableauMajorants n w) (scales : AlphaEven hg (2*j) → ℚ)
    (ans : AllowedAnswers (WrittenImprovementSig n)) {c next : WrittenNormalizedMajorant n r}
    (out : (writtenImprovementOuterStep Θ target (fun z =>
        smoothImprovementRound p Θ D table one x e f part a₀ z.2.2 z.1 z.2.1 pieces scales) c).Out
          ans (some (.inl next))) :
    let T := (tableWrittenWeylLattice table one x ((2*j) • ω δ g) e).2
    next.2.2 = c.2.2/(Θ : ℚ)^2 ∧ ∀ i j k, (next.2.1 i j k).den ≤
      3*tableNormalizeGrid (n*p) table T (writtenImprovementRawScale Θ a₀ c.2.2) := by
  exact smoothImprovementRound_normalized p Θ D table one x e f part a₀ c.2.2 c.1 c.2.1 pieces scales ans
    (writtenImprovementOuterStep_round_out Θ target _ ans out).2

end PrimeFiltration
