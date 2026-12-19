import PrimeFiltration.PeriodImprovementAdvance
import PrimeFiltration.PeriodImprovementTrialCases

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix
open scoped ENNReal

variable {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]

/-- Each accepted continuation is obtained by applying the written
postprocessing to an accepted raw trial result. -/
theorem writtenImprovementAdvanceTrial_out {hg : g ∈ Set.Ioo 0 δ} (p Θ : ℕ)
    (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) (ans : AllowedAnswers (WrittenImprovementSig n))
    {y : WrittenImprovementState n r ⊕ WrittenImprovementResult n r}
    (out : (writtenImprovementAdvanceTrial (hg := hg) p Θ cells x e f a₀ s degree T q G χ X).Out ans (some y)) :
    ∃ a, (writtenImprovementTrial p Θ cells x e f a₀ s q G χ X).Out ans (some a) ∧
      writtenImprovementAdvance (hg := hg) p Θ cells e T s degree X a = some y := by
  obtain ⟨a,ha,h⟩ := Alg.out_andThen.1 out
  exact ⟨a,ha,(Alg.out_step.1 h).symm⟩

theorem writtenImprovementAdvanceTrial_prob {hg : g ∈ Set.Ioo 0 δ} (p Θ : ℕ)
    (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) (laws : Laws (WrittenImprovementSig n))
    (Good : WrittenImprovementTrialResult n r → Prop) (ε : ℝ≥0∞)
    (draw : (writtenImprovementTrial p Θ cells x e f a₀ s q G χ X).prob laws
      (fun o => ∀ a ∈ o, ¬Good a) ≤ ε)
    (progress : ∀ a, (writtenImprovementTrial p Θ cells x e f a₀ s q G χ X).Out laws.ans (some a) →
      Good a → writtenImprovementAdvance (hg := hg) p Θ cells e T s degree X a ≠ none) :
    (writtenImprovementAdvanceTrial (hg := hg) p Θ cells x e f a₀ s degree T q G χ X).prob laws
      (· = none) ≤ ε := by
  classical
  unfold writtenImprovementAdvanceTrial Alg.andThen
  refine (Alg.prob_bind_le (P := fun o => ∀ a ∈ o, ¬Good a) (r' := 0) draw ?_).trans_eq (add_zero _)
  rintro (_ | a) out good
  · exact (good (by simp)).elim
  · have ha : Good a := by simpa using good
    exact (Alg.prob_eq_zero (ans := laws.ans) (fun z hz none =>
      progress a out ha ((Alg.out_step.1 hz).symm.trans none))).le

end PrimeFiltration.OneField
