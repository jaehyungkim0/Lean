import PrimeFiltration.PeriodImprovementTrial

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix

variable {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]

/-- Every successful trial has one accepted written draw and a reply to
its actual rounded plane query. -/
theorem writtenImprovementTrial_out (p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (answers : AllowedAnswers (WrittenImprovementSig n))
    {out : WrittenImprovementTrialResult n r}
    (h : (writtenImprovementTrial p Θ cells x e f a₀ s q G χ X).Out answers (some out)) :
    ∃ S : WrittenImprovementSample n r,
      (writtenImprovementDraw p Θ cells x e f s q G χ).Out (fun a => answers (.inl a)) (some S) ∧
      ∃ a : WrittenPlaneReply n, answers (.inr (writtenImprovementPlaneQuery Θ S.2.2)) a ∧
        writtenImprovementReply p Θ cells a₀ s q G χ X S a = some out := by
  unfold writtenImprovementTrial at h
  obtain ⟨S, hS, trial⟩ := Alg.out_andThen.1 h
  refine ⟨S, Alg.out_inl.1 hS, ?_⟩
  obtain ⟨w, queryOut, rest⟩ := Alg.out_bind.mp trial
  obtain rfl := Alg.out_step.mp queryOut
  obtain ⟨a, aOut, result⟩ := Alg.out_bind.mp rest
  exact ⟨a, Alg.out_ask.1 aOut, (Alg.out_step.mp result).symm⟩

end PrimeFiltration.OneField
