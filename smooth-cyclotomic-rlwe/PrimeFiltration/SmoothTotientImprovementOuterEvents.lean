import PrimeFiltration.SmoothTotientImprovementOuterStateTransition
import PrimeFiltration.SmoothTotientImprovementOuter
import PrimeFiltration.PeriodBoundedRankEvents

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square Matrix OneField
open scoped ENNReal

/-- Once a uniform cost per written round is known, the logarithmic
scale measure bounds the entire fixed-child outer search. -/
theorem smoothImprovementOuter_events {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    {hg : g ∈ Set.Ioo 0 δ} {w : AlphaEven hg (2*j) → ℕ}
    (p Θ attempts : ℕ) [NeZero p] {N : ℕ} (D : Matrix (Fin N) (Fin n) ℚ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (w a) ≃ SST a.1.nu)
    (a₀ target : ℚ) (initial : WrittenNormalizedMajorant n r)
    (pieces : WrittenTableauMajorants n w) (scales : AlphaEven hg (2*j) → ℚ)
    (laws : Laws (WrittenImprovementSig n)) {C : ℝ≥0∞}
    (large : 2 ≤ Θ) (positive : 0 < target)
    (cost : ∀ c : WrittenNormalizedMajorant n r, (Θ : ℚ)^22*target < c.2.2 →
      (smoothImprovementRound p Θ D table one x e f part a₀ c.2.2 c.1 c.2.1 pieces scales).events laws ≤ C) :
    (smoothImprovementOuter p Θ attempts D table one x e f part a₀ target initial pieces scales).events laws ≤
      (periodImprovementScaleMeasure initial.2.2 ((Θ : ℚ)^22*target) + 1) * (1 + (attempts * (C + 1) + 1)) := by
  classical
  let stop := (Θ : ℚ)^22*target
  let m (c : WrittenNormalizedMajorant n r) := periodImprovementScaleMeasure c.2.2 stop
  let round (c : WrittenNormalizedMajorant n r) :=
    smoothImprovementRound p Θ D table one x e f part a₀ c.2.2 c.1 c.2.1 pieces scales
  let step := writtenImprovementOuterStep Θ target round
  have decrease (c v : WrittenNormalizedMajorant n r) (_ : True) (out : (step c).Out laws.ans (some (.inl v))) :
      True ∧ m v < m c := by
    obtain ⟨above, _⟩ := writtenImprovementOuterStep_round_out Θ target round laws.ans out
    have scale := (smoothImprovementOuterStep_next p Θ D table one x e f part a₀ target pieces scales laws.ans out).1
    have stopPos : 0 < stop := by
      have pos : (0 : ℚ) < Θ := by exact_mod_cast (show 0 < Θ by omega)
      exact mul_pos (pow_pos pos _) positive
    refine ⟨trivial, ?_⟩
    dsimp only [m]
    rw [scale]
    exact periodImprovementScaleMeasure_lt stopPos (lt_of_not_ge above) large
  have stepCost (c : WrittenNormalizedMajorant n r) (_ : True) : (step c).events laws ≤ C := by
    unfold step writtenImprovementOuterStep
    split
    · exact zero_le
    · rename_i above
      have h := Alg.wp_bind_le (r' := 0) (laws.good 1) (cost c (lt_of_not_ge above))
        (k := fun o => (pure (o.map (Sum.elim Sum.inl (fun Y => Sum.inr (Sum.inr Y)))) :
          Alg (WrittenImprovementSig n) (Option (WrittenNormalizedMajorant n r ⊕ WrittenImprovementOutput n r δ))))
        (fun _ _ => by simp)
      rw [add_zero] at h
      exact h
  exact periodBoundedRankDescent_events attempts step laws (fun _ => True) m initial trivial decrease stepCost

end PrimeFiltration
