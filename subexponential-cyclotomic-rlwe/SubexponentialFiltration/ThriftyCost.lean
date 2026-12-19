import SubexponentialFiltration.ExpectedHostCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Alg
open scoped ENNReal

/-- Convert a bound on the workspace and the steps between events to
expected time. The count is for the entire closed computation, so a
polynomial input-length factor is paid only once. -/
theorem thrifty_solves_with_events {S : Interface} [InterfaceCode S] {α : Type} [Enc α]
    {O : Oracles S} {c x : BinaryTree} {t : Alg S α} {P : α → Prop} {Z Q : ℕ}
    {E : ℝ≥0∞}
    (run : Thrifty O.ans c x t Z) (sure : t.Sure O.ans P)
    (calls : t.Asks O.ans (fun q => (InterfaceCode.q q).size ≤ Q))
    (events : t.events O.laws ≤ E) :
    Solves O c x t P ((1+E)*(17*Z+Q+1 : ℕ)) := by
  have prices := calls.mono (fun q h => (O.price_le q).trans h)
  refine ⟨sure, ?_, run.sim.takes.mono ?_⟩
  · refine (Oracles.cost_le prices).trans ?_
    calc
      _ ≤ (↑Q + 1 : ℝ≥0∞) * E := mul_le_mul' le_rfl events
      _ ≤ (1+E)*(17*Z+Q+1 : ℕ) := by
        rw [mul_comm (↑Q + 1 : ℝ≥0∞) E]
        exact mul_le_mul' le_add_self (by exact_mod_cast (by omega : Q+1 ≤ 17*Z+Q+1))
  · have space : Z+16*Z+1 ≤ 17*Z+Q+1 := by omega
    let K : ℝ≥0∞ := (Z+16*Z : ℕ)
    change K + (K+1)*_ ≤ _
    calc
      _ ≤ (K+1)*(1+E) := by
        rw [mul_one_add]
        exact add_le_add le_self_add (mul_le_mul' le_rfl events)
      _ ≤ _ := by
        rw [mul_comm (K+1)]
        exact mul_le_mul' le_rfl (by dsimp [K]; exact_mod_cast space)

end SubexponentialFiltration
