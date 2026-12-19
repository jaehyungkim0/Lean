import QL.Text.Alg.Semantics.Wp

namespace SubexponentialFiltration

open QL QL.Alg
open scoped ENNReal

/-- A scalar payoff bounds a stateful interpreter when each call
preserves the state invariant used by the comparison. -/
theorem wp_le_underState {S : Interface} {α ω : Type}
    {E : FnT S ω} {L : Fn S ℝ≥0∞} {ans : AllowedAnswers S} {τ : ℝ≥0∞}
    {t : Alg S α} {f : α → ω → ℝ≥0∞} {g : α → ℝ≥0∞} {inv : ω → Prop}
    (good : E.Good ans)
    (calls : ∀ q, t.Asked ans q → ∀ v w,
      (∀ a, ans q a → ∀ μ, inv μ → v a μ ≤ w a) →
      ∀ μ, inv μ → E q v μ ≤ L q w)
    (out : ∀ a, t.Out ans a → ∀ μ, inv μ → f a μ ≤ g a)
    {μ : ω} (initial : inv μ) : t.wp E τ f μ ≤ t.wp L τ g := by
  classical
  induction t generalizing μ with
  | pure a => exact out a rfl μ initial
  | note => exact out () rfl μ initial
  | ask q => exact calls q rfl _ _ out μ initial
  | bind t k ih ih' =>
    rw [wp_bind, wp_bind]
    exact ih (fun q asked => calls q asked.left)
      (fun a reached ν valid => ih' a (fun q asked => calls q (asked.right reached))
        (fun b leaves => out b ⟨a,reached,leaves⟩) valid) initial
  | loop b s ih =>
    change _ ≤ ⨅ X : _ → ℝ≥0∞, ⨅ _ : ∀ i, τ + (b i).wp L τ (Sum.elim X g) ≤ X i, X s
    refine le_iInf₂ fun X hX => ?_
    let Y i (ν : ω) := if inv ν then X i else ⊤
    refine (wp_loop_le_of_inv (τ := τ) (f := f) good (Reach ans b s) Y .refl
      (fun _ _ reach step => reach.tail step) ?_ μ).trans_eq (ite_eq_left initial)
    intro i reach ν
    by_cases valid : inv ν
    · have body := ih i (fun q asked => calls q (asked.body reach)) (f := Sum.elim Y f) (g := Sum.elim X g)
        (fun a seen ν ok => by
          cases a with
          | inl a => exact (ite_eq_left ok).le
          | inr a => exact out a ⟨i,reach,seen⟩ ν ok)
        valid
      exact (add_le_add (le_refl τ) body).trans (by simpa only [Y, ite_eq_left valid] using hX i)
    · exact le_top.trans_eq (ite_eq_right valid).symm

end SubexponentialFiltration
