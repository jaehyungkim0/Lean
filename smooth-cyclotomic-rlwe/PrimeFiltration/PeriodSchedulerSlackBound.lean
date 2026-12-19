import PrimeFiltration.PeriodSchedulerSlackCost
import QL.P01.Counts.Sizes.Approx

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx Real

/-- The starting slack has polynomial magnitude, in addition to polynomial bit size. -/
theorem periodInitialSlack_bounded {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hx : Poly Γ x) :
    PBdR Γ fun i => (periodInitialSlack (T i) (x i) : ℝ) := by
  let w i := (writtenDegreePoint (T i) (x i).2 (writtenLatticeCarrier (x i))).2
  let b i := writtenIntegralMetricScale (x i)
  let a i := max 1 (log (b i) - 2 * slopeOf (n i) (δ i) (w i))
  have hw : Poly Γ w := (writtenDegreePoint_poly hn hδ hT hx.snd (writtenLatticeCarrier_poly hn hδ hx)).snd
  have hb : Poly Γ b := writtenIntegralMetricScale_poly hn hδ hx
  have slope : PBdR Γ fun i => slopeOf (n i) (δ i) (w i) := by
    simpa only [slopeOf] using (PLog.ratCast hw).neg.div_natCast
      (n := fun i => 2 * n i * δ i)
  have hA : PBdR Γ a := PBdR.one.max ((PLog.natCast hb).sub ((PBdR.ofNat 2).mul slope))
  refine ((PBdR.ofNat 4).mul hA).of_mem_Icc fun i => ?_
  have near : Near (periodInitialSlack (T i) (x i)) (a i) :=
    simeq_spec (one_pos.trans_le (le_max_left ..))
  exact ⟨near.pow.pos.le, near.le_four⟩

end PrimeFiltration.OneField
