import QL.Text.Alg.Cost.Events
import QL.Text.Alg.Loops.Attempts

namespace SubexponentialFiltration

open QL
open scoped ENNReal

theorem events_bind {S : Interface} {α β : Type} {t : Alg S α} {f : α → Alg S β} {r s : ℝ≥0∞}
    (first : t.events (.on ⊤) ≤ r) (next : ∀ a, (f a).events (.on ⊤) ≤ s) :
    (t.bind f).events (.on ⊤) ≤ r+s :=
  Alg.wp_bind_le (Laws.good _ _) first (fun a _ => next a)

theorem events_bind_step {S : Interface} {α β : Type} [Enc β]
    {t : Alg S α} {f : α → β} {r : ℝ≥0∞} (first : t.events (.on ⊤) ≤ r) :
    (t.bind fun a => Alg.step [] (f a)).events (.on ⊤) ≤ r := by
  simpa only [add_zero] using events_bind (s := 0) first (fun _ => le_of_eq (Alg.wp_step (f := 0)))

theorem events_andThen {S : Interface} {α β : Type} {t : Alg S (Option α)} {f : α → Alg S (Option β)}
    {r s : ℝ≥0∞} (first : t.events (.on ⊤) ≤ r) (next : ∀ a, (f a).events (.on ⊤) ≤ s) :
    (t.andThen f).events (.on ⊤) ≤ r+s := by
  apply events_bind first
  rintro (_ | a)
  · exact zero_le
  · exact next a

theorem events_tries {S : Interface} {α : Type} {t : Alg S (Option α)} (N : ℕ)
    {r : ℝ≥0∞} (bound : t.events (.on ⊤) ≤ r) :
    (Alg.tries N t).events (.on ⊤) ≤ N*(r+1)+1 :=
  Alg.wp_tries bound

theorem events_forEachUntil {S : Interface} {α β σ : Type} {l : List β} {state : σ}
    {k : β → σ → Alg S (σ ⊕ α)} {r : ℝ≥0∞}
    (bound : ∀ a ∈ l, ∀ s, (k a s).events (.on ⊤) ≤ r) :
    (Alg.forEachUntil l state k).events (.on ⊤) ≤ 1+(l.length : ℝ≥0∞)*(1+r) :=
  Alg.wp_forEachUntil_le (Laws.good _ _) (fun _ _ => True) trivial
    (fun _ _ _ _ _ _ _ _ => trivial) (fun u a v s eq _ => bound a (by simp [eq]) s)

theorem events_forEach {S : Interface} {β σ : Type} {l : List β} {state : σ}
    {k : β → σ → Alg S σ} {r : ℝ≥0∞}
    (bound : ∀ a ∈ l, ∀ s, (k a s).events (.on ⊤) ≤ r) :
    (Alg.forEach l state k).events (.on ⊤) ≤ 1+(l.length : ℝ≥0∞)*(1+r) :=
  Alg.wp_forEach_le (Laws.good _ _) (fun _ _ => True) trivial
    (fun _ _ _ _ _ _ _ _ => trivial) (fun u a v s eq _ => bound a (by simp [eq]) s)

theorem events_inl {S S' : Interface} {α : Type} (t : Alg S α) :
    (t.inl (S' := S')).events (.on ⊤) = t.events (.on ⊤) := by
  unfold Alg.events
  rw [Alg.wp_inl]
  rfl

theorem events_mapTry {S : Interface} {β γ : Type} {l : List β}
    {f : β → Alg S (Option γ)} {r : ℝ≥0∞} (h : ∀ a ∈ l, (f a).events (.on ⊤) ≤ r) :
    (Alg.mapTry l f).events (.on ⊤) ≤ 1+(l.length : ℝ≥0∞)*(1+r) := by
  unfold Alg.mapTry
  refine (events_bind (s := 0) (events_forEachUntil fun a ha s => ?_) (fun _ => le_rfl)).trans_eq (add_zero _)
  exact (events_bind (s := 0) (h a ha) (fun _ => le_rfl)).trans_eq (add_zero _)

end SubexponentialFiltration
