import QL.P01.Maps.Text
import QL.P01.Approx.Kit

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Square

/-- The scheduler uses the same dyadic tolerances as the descent calculus. -/
noncomputable def periodSchedulerWeight [DegreeFacts] [Part3.Apps] [Pow2Rule]
    (δ g j : ℕ) : Shape δ → ℝ :=
  wOf δ g j (fun a => epsNear δ g (2 * j) a)

theorem periodSchedulerWeight_spec [DegreeFacts] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {δ g j : ℕ} (hg : 0 < g) (hδ : g < δ) (hj : 2 ^ δ ^ 2 ≤ 2 * j) :
    (∀ a ∈ Pset δ g j, 0 < periodSchedulerWeight δ g j a) ∧
      WeightBound δ g j (periodSchedulerWeight δ g j) := by
  have hj₀ : 0 < 2 * j := (Nat.two_pow_pos _).trans_le hj
  have eps := isEps_epsNear (g := g) (by omega : 2 ≤ δ) hj₀
  exact ⟨fun _ => eps.wOf_pos (by omega), eps.weightBound hg hδ hj⟩

/-- Identify the model weight with the actual descent calculus at the same partition. -/
theorem periodSchedulerWeight_calculus [DegreeFacts] [WeylFacts] [FlagFacts]
    [Part3.Apps] [Pow2Rule] {E : Type} [Field E] [NumberField E]
    {δ g j : ℕ} (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ)
    (a : AlphaEven hg (2 * j)) :
    ((calculus U hg j).w a : ℝ) = periodSchedulerWeight δ g j a.1.sh :=
  calculus_w U hg j a

end PrimeFiltration.OneField
