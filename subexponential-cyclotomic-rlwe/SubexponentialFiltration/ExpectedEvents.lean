import SubexponentialFiltration.EventBudget
import QL.Text.Alg.Cost.Total

namespace SubexponentialFiltration

open QL Alg
open scoped ENNReal

/-- The scheduler retains its probabilistic law for ordinary queries.
The replacement service is charged for its own events and the answer
tick, using its certified support for the scheduler's service answers. -/
theorem events_answer_mixed {S T : Interface} {α : Type} {L : Laws S} {allowed : AllowedAnswers T}
    {t : Alg (S ⊞ T) α} {serve : ∀ q, Alg S (T.Answer q)} {c : ℝ≥0∞} (h1 : 1 ≤ c)
    (sure : ∀ q, t.Asked (L.ans.add allowed) (.inr q) → (serve q).Sure L.ans (allowed q))
    (cost : ∀ q, t.Asked (L.ans.add allowed) (.inr q) → (serve q).events L ≤ c-1) :
    (t.answer serve).events L ≤ c * t.events (L.add (.on allowed)) := by
  let O := (L.add (.on allowed))
  let price : (S ⊞ T).Query → ℝ≥0∞ := Sum.elim (fun _ => 1) (fun _ => c)
  have same : O.ans = L.ans.add allowed := by
    funext q x
    cases q with
    | inl q => rfl
    | inr q =>
      change (Laws.on allowed).ans q x = allowed q x
      exact propext Laws.ans_on
  have priceBound : t.wp (O.fn price) 1 0 ≤ c * t.events O :=
    wp_le_mul_events h1 (by rintro (s|s) _; exacts [h1,le_rfl])
  refine le_trans ?_ priceBound
  simp only [Alg.answer,Alg.events,Alg.wp_subst]
  refine wp_mono_fn (O.good price) le_rfl ?_
  rw [same]
  intro q seen f
  cases q with
  | inl q => exact le_rfl
  | inr q =>
    change ((Alg.tick : Alg S Unit).bind fun _ => serve q).wp (L.fn 1) 1 f ≤
      (Laws.on allowed).fn (fun _ => c) q f
    have hT : ((Alg.tick : Alg S Unit).bind fun _ => serve q).events L ≤ c := by
      rw [Alg.events,Alg.wp_bind,Alg.wp_tick]
      have h := add_le_add (le_refl (1 : ℝ≥0∞)) (cost q seen)
      calc
        _ ≤ 1+(c-1) := h
        _ = c := by rw [add_comm,tsub_add_cancel_of_le h1]
    exact Alg.wp_le_on (h := fun q => (Alg.tick : Alg S Unit).bind fun _ => serve q) (L.good 1)
      (Alg.Sure.tick_bind (sure q seen)) hT f

theorem events_bind_step_laws {S : Interface} {L : Laws S} {α β : Type} [Enc β]
    {t : Alg S α} {f : α → β} {E : ℝ≥0∞} (h : t.events L ≤ E) :
    (t.bind fun a => Alg.step [] (f a)).events L ≤ E := by
  simp only [Alg.events,Alg.wp_bind,Alg.wp_step]
  exact h

end SubexponentialFiltration
