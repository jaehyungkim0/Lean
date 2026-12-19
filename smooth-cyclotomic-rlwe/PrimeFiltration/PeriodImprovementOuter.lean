import PrimeFiltration.PeriodImprovementOuterThreshold

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix

/-- Return a sufficiently small majorant, keep an improved one for the
next round, or finish with the flag returned by that round. -/
noncomputable def writtenImprovementOuterStep {n r δ : ℕ} {S : Interface} (Θ : ℕ) (target : ℚ)
    (round : WrittenNormalizedMajorant n r → Alg S (Option (WrittenImprovementOutput n r δ)))
    (c : WrittenNormalizedMajorant n r) :
    Alg S (Option (WrittenNormalizedMajorant n r ⊕ WrittenImprovementOutput n r δ)) := by
  classical
  exact if c.2.2 ≤ (Θ : ℚ)^22*target then pure (some (.inr (.inl c)))
    else (round c).bind fun o => pure (o.map (Sum.elim Sum.inl (fun Y => .inr (.inr Y))))

/-- Repeated improvement at fixed child majorants. The number of outer
rounds is bounded by the decreasing logarithmic scale measure. -/
noncomputable def writtenImprovementOuter {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    {hg : g ∈ Set.Ioo 0 δ} {w : AlphaEven hg (2*j) → ℕ}
    (p Θ attempts : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (w a) ≃ SST a.1.nu)
    (a₀ target : ℚ) (initial : WrittenNormalizedMajorant n r)
    (pieces : WrittenTableauMajorants n w) (scales : AlphaEven hg (2*j) → ℚ) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementOutput n r δ)) :=
  let improve (c : WrittenNormalizedMajorant n r) :=
    writtenImprovementRound p Θ cells x e f part a₀ c.2.2 c.1 c.2.1 pieces scales
  periodBoundedRankDescent attempts (writtenImprovementOuterStep Θ target improve) initial

end PrimeFiltration.OneField
