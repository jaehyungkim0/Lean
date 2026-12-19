import SubexponentialFiltration.FullPlane
import SubexponentialFiltration.ChartEvents
import QL.Text.Alg.Cost.Rounds

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix
open scoped ENNReal

noncomputable def fullPlaneEventBudget (N n m k p tries depth H : ℕ) : ℕ :=
  scheduledPlaneEvents N n m k + (1+(splitRootList m p).length*
    (1+(depth+1)*(1+(p+1)*(1+tries*scheduledValueEvents (n := n) N m k H))))

theorem fullPlaneAttempt_events [Part3.Apps] [Pow2Rule] {N₀ n : ℕ}
    (m k : ℕ) [NeZero m] (C : Matrix (Fin N₀) (Fin (n+1)) ℤ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (w : WrittenShearQuery (n+1)) (H : ℕ) :
    let p := leastCyclotomicSplitPrime m
    let x := tableWrittenFreePlane T one w
    let depth := reconstructionDepth (writtenMinorHeight m T x)
    ( ∀ a ∈ splitRootList m p, ∀ e ≤ depth+1, ∀ t, ValidResidueLine p e t →
      valueHorizon T (writtenChartAt m p a (e-1) (writtenAmbientColumns C)
        (writtenUnitCoordinates T) T one x t).2 ≤ H) →
    (fullPlaneAttempt m k C T one w).events (.on ⊤) ≤
      (fullPlaneEventBudget m.totient (n+1) m k p (chartRetryCount m p depth) depth H : ℝ≥0∞) := by
  intro p x depth cap
  have hp : p.Prime := (leastCyclotomicSplitPrime_spec m).1
  have pPrime : Fact p.Prime := ⟨hp⟩
  let D := C.map (Int.castRingHom ℚ)
  unfold fullPlaneAttempt scheduledPlaneOrLine fullPlaneEventBudget
  push_cast
  refine events_bind (scheduledPlane_events m.totient m k D T one _) ?_
  rintro (_ | form)
  · refine (events_bind (s := 0) (events_bind_step ?_) (fun _ => le_rfl)).trans_eq (add_zero _)
    exact collectWrittenCharts_events m.totient m k p (chartRetryCount m p depth) depth
      hp.one_lt D _ _ T one x cap
  · exact zero_le

/-- Retrying a guarded plane attempt costs at most twice the event bound
plus two. The event bound includes queries and control-flow rounds. -/
theorem planeRetry_events {S : Interface} {L : Laws S} {α : Type} {trial : Alg S (Option α)} {E : ℝ≥0∞}
    (events : trial.events (.on ⊤) ≤ E) (failure : trial.prob L (· = none) ≤ 1/8) :
    (Alg.retry trial).events L ≤ 2*(1+E) := by
  refine (Alg.wp_retry_le_of_prob (y := 0) ((Alg.events_mono (L := L) (fun _ _ _ => trivial)).trans events)
      failure ?_ (fun _ _ => le_rfl)).trans_eq (add_zero _)
  calc
    _ ≤ 1+E+(1/2:ℝ≥0∞)*(2*(1+E)) := by gcongr; norm_num
    _ = _ := by rw [← mul_assoc,show (1/2:ℝ≥0∞)*2 = 1 by rw [one_div]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_mul,two_mul]

end SubexponentialFiltration
