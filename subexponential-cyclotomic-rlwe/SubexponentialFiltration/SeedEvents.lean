import SubexponentialFiltration.PlaneSeed
import SubexponentialFiltration.ScalarEvents

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix
open scoped ENNReal

theorem seedSplitRound_events {n : ℕ} (m tries : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) (scale : ℚ) :
    (seedSplitRound m tries T one x scale).events (.on ⊤) ≤ (3*splitProductEvents (n+1) m tries : ℕ) := by
  unfold seedSplitRound
  push_cast
  refine le_trans (events_andThen (splitProductRound_events m tries T one _ _) fun a =>
    events_andThen (splitProductRound_events m tries T one _ _) fun b =>
      events_andThen (splitProductRound_events m tries T one _ _) (s := 0) fun c => le_rfl) ?_
  ring_nf
  exact le_rfl

theorem classicalPlaneSeed_events {n : ℕ} (m k tries : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (A : ℚ) (req : GeneralPlaneRequest (n+1)) :
    (classicalPlaneSeed m k tries T one A req).events (.on ⊤) ≤ (3*splitProductEvents (n+1) m tries : ℕ) := by
  unfold classicalPlaneSeed guardGeneralForm
  exact (events_andThen (seedSplitRound_events m tries T one _ _) (s := 0) (fun _ => le_rfl)).trans_eq (add_zero _)

end SubexponentialFiltration
