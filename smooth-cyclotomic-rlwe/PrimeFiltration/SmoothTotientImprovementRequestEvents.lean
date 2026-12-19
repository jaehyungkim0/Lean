import PrimeFiltration.PeriodRequestEventBounds
import PrimeFiltration.SmoothTotientImprovementOuterEvents
import PrimeFiltration.SmoothTotientQuadricEvents
import PrimeFiltration.SmoothTotientSchedulerImprovement

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Square Matrix Module Real OneField
open scoped ENNReal

/-- The bit length of the input forms is irrelevant to the event estimate.
The initial log gap, query shape, and field degree give its bound. -/
theorem smoothSchedulerImprovementRaw_events [Part3.Apps] [Pow2Rule]
    {p n δ D Θ g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    [NeZero p] {N : ℕ} (D₀ : Matrix (Fin N) (Fin n) ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ) (planeScale target : ℚ)
    (init : WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω δ g)))
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1)))
    (laws : Laws (writtenPlaneSig n)) {B : ℝ}
    (nPos : 0 < n) (cols : 2*j ≤ D) (large : 2 ≤ Θ)
    (sPos : 0 < init.2.2) (tPos : 0 < target)
    (gap : log (init.2.2 : ℝ) - log (target : ℝ) ≤ B) :
    let k := ⌈2 * max 0 B⌉₊
    (smoothSchedulerImprovementRaw hg p Θ D₀ T one x planeScale target init children).events (gauss.add laws) ≤
      (k+2 : ℕ) * (1 + ((k+5 : ℕ) * (periodSchedulerRoundEventBound n δ D + 1) + 1)) := by
  intro k
  let ν := (2*j) • ω δ g
  let r := writtenShapeRank ν
  let R := periodSchedulerSamplingRank n δ D
  let m := periodSchedulerTableauCount δ D
  let L := gauss.add laws
  let stop := (Θ : ℚ)^22*target
  let tries := periodImprovementOuterAttempts init.2.2 stop
  let pieces := periodSchedulerPieces hg children
  have dim : r*n ≤ R := periodSchedulerSamplingRank_le (D := D) (ν := ν) (by
    rw [show ν.cols = 2*j by simp [ν, cols_smul, cols_ω hg.1 hg.2.le]]
    exact cols.trans (Nat.le_mul_of_pos_left _ two_pos))
  have hr : r ≤ R := (Nat.le_mul_of_pos_right _ nPos).trans dim
  have hc : Fintype.card (AlphaEven hg (2*j)) ≤ m := periodSchedulerTableauCount_le hg cols
  have quad := periodQuadricEventBound_le hg hr hc
  have step (c : WrittenNormalizedMajorant n r) (_ : stop < c.2.2) :
      (smoothImprovementRound (hg := hg) p Θ D₀ T one x (Enumeration.equiv (SST ν))
        (Enumeration.equiv (SST (j • ω δ g))) (fun a => Enumeration.equiv (SST a.1.nu))
        planeScale c.2.2 c.1 c.2.1 (fun a => ((pieces a).1,(pieces a).2.1)) (fun a => (pieces a).2.2)).events L ≤
      periodSchedulerRoundEventBound n δ D := by
    refine (smoothImprovementRound_events p Θ D₀ T one x _ _ _ planeScale c.2.2 c.1 c.2.1 _ _ laws).trans ?_
    have bound : periodTripleEventBound (periodQuadricEventBound hg j r) +
        (r*n+1) * (1 + (periodImprovementAttempts r n * 3 + 1)) ≤ periodSchedulerRoundEventBound n δ D := by
      unfold periodSchedulerRoundEventBound
      have tries_le : periodImprovementAttempts r n ≤ periodImprovementAttempts R n := by
        unfold periodImprovementAttempts
        gcongr
        exact Nat.size_le_size (by gcongr)
      unfold periodTripleEventBound at *
      dsimp only
      gcongr
    exact_mod_cast bound
  have main := smoothImprovementOuter_events p Θ tries D₀ T one x (Enumeration.equiv (SST ν))
    (Enumeration.equiv (SST (j • ω δ g))) (fun a => Enumeration.equiv (SST a.1.nu))
    planeScale target init (fun a => ((pieces a).1,(pieces a).2.1)) (fun a => (pieces a).2.2) L large tPos step
  have counter : periodImprovementScaleMeasure init.2.2 stop ≤ k+1 :=
    periodImprovementScaleMeasure_le_gap sPos tPos (by omega : 1 ≤ Θ) gap
  have retry : tries ≤ k+5 := periodImprovementOuterAttempts_le_gap sPos tPos (by omega : 1 ≤ Θ) gap
  refine main.trans ?_
  have a : ((periodImprovementScaleMeasure init.2.2 stop : ℕ) : ℝ≥0∞) + 1 ≤ (↑(k+2) : ℝ≥0∞) := by
    exact_mod_cast (show periodImprovementScaleMeasure init.2.2 stop + 1 ≤ k+2 by omega)
  gcongr

end PrimeFiltration
