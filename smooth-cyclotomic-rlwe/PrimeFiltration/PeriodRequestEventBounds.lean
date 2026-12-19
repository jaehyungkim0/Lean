import PrimeFiltration.PeriodQuadricEvents
import PrimeFiltration.PeriodSchedulerGapBound
import PrimeFiltration.PeriodSchedulerBudgets
import QL.P01.Shape.Poly
import QL.Num.Nat.Size

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Square Matrix Module
open scoped ENNReal

/-- Uniform count of the shapes visited by either side of a tableau round. -/
def periodSchedulerTableauCount (δ D : ℕ) : ℕ := (D+1)^δ

def periodSchedulerRoundEventBound (n δ D : ℕ) : ℕ :=
  let r := periodSchedulerSamplingRank n δ D
  let m := periodSchedulerTableauCount δ D
  periodTripleEventBound (7 + periodRoundingEventBound m +
    periodTripleEventBound (periodTripleEventBound
      (periodHistoryEventBound (tableauRoundCount r (cLow δ)) + periodRoundingEventBound m))) +
    (r*n+1) * (1 + (periodImprovementAttempts r n * 3 + 1))

def periodSchedulerImprovementEventBound (n δ D gap : ℕ) : ℕ :=
  2 * (1 + (gap + 2) * (1 + ((gap + 5) * (periodSchedulerRoundEventBound n δ D + 1) + 1)))

theorem periodSchedulerTableauCount_le {δ g j D : ℕ} (hg : g ∈ Set.Ioo 0 δ) (cols : 2*j ≤ D) :
    Fintype.card (AlphaEven hg (2*j)) ≤ periodSchedulerTableauCount δ D := by
  calc
    _ ≤ Fintype.card (Alpha hg (2*j)) := Fintype.card_subtype_le _
    _ ≤ (Shape.list δ (2*j)).length := (Enumeration.card_eq _).ge.trans (List.length_filterMap_le _ _)
    _ ≤ (2*j+1)^δ := Shape.length_list_le δ _
    _ ≤ _ := Nat.pow_le_pow_left (Nat.succ_le_succ cols) _

theorem periodQuadricEventBound_le {δ g j r R M : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (rank : r ≤ R) (shapes : Fintype.card (AlphaEven hg (2*j)) ≤ M) :
    periodQuadricEventBound hg j r ≤ 7 + periodRoundingEventBound M +
      periodTripleEventBound (periodTripleEventBound
        (periodHistoryEventBound (tableauRoundCount R (cLow δ)) + periodRoundingEventBound M)) := by
  have low : (writtenQuadricLowSet hg j).card ≤ M :=
    (Finset.card_le_univ _).trans shapes
  have high : (writtenTableauHighSet hg j).card ≤ M :=
    (Finset.card_le_univ _).trans shapes
  have rounds : tableauRoundCount r (cLow δ) ≤ tableauRoundCount R (cLow δ) := by
    unfold tableauRoundCount
    exact Nat.succ_le_succ (Nat.log2_mono (by gcongr))
  unfold periodQuadricEventBound periodRoundingEventBound periodTripleEventBound periodHistoryEventBound
  gcongr

end PrimeFiltration.OneField
