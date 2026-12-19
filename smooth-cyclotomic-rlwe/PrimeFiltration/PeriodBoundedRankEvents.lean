import PrimeFiltration.PeriodBoundedRankDescent
import QL.Text.Alg.Cost.Basic

namespace PrimeFiltration.OneField

open QL
open scoped ENNReal

/-- A bounded batch costs at most its attempt count times the charge of
an attempt. A strict descent bounds the number of such batches. -/
theorem periodBoundedRankDescent_events {S : Interface} {σ α : Type}
    (attempts : ℕ) (step : σ → Alg S (Option (σ ⊕ α))) (laws : Laws S)
    (I : σ → Prop) (m : σ → ℕ) (s : σ) (init : I s) {C : ℝ≥0∞}
    (less : ∀ u v, I u → (step u).Out laws.ans (some (.inl v)) → I v ∧ m v < m u)
    (cost : ∀ u, I u → (step u).events laws ≤ C) :
    (periodBoundedRankDescent attempts step s).events laws ≤
      (m s + 1) * (1 + (attempts * (C + 1) + 1)) := by
  refine Alg.wp_loop_measure (laws.good 1) I m init
    (fun u v hu out => less u v hu (periodBoundedRankBody_continue out)) ?_
  intro u hu
  have tries := Alg.wp_tries (N := attempts) (cost u hu)
  have bound := Alg.wp_bind_le (r' := 0) (laws.good 1) tries
    (k := fun o => pure (o.elim (Sum.inr none) (Sum.elim Sum.inl (fun a => Sum.inr (some a)))))
    (fun _ _ => le_rfl)
  rw [add_zero] at bound
  exact bound

end PrimeFiltration.OneField
