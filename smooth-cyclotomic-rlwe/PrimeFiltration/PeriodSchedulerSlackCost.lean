import PrimeFiltration.PeriodSchedulerSlack
import PrimeFiltration.PeriodDegreePointCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx Real

theorem periodInitialSlack_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => periodInitialSlack (T i) (x i) := by
  have b := writtenIntegralMetricScale_poly hn hδ hx
  have w := (writtenDegreePoint_poly hn hδ hT hx.snd (writtenLatticeCarrier_poly hn hδ hx)).snd
  have h := PolyA.one.max ((PolyA.logNat b).sub ((PolyA.ofNat 2).mul (.slopeOf hn.toPoly hδ.toPoly w)))
  exact Poly.simeq_of_app (PLog.of_one_le h fun _ => le_abs.2 (.inl (le_max_left ..))) h
    fun _ => (zero_lt_one.trans_le (le_max_left ..)).ne'

end PrimeFiltration.OneField
