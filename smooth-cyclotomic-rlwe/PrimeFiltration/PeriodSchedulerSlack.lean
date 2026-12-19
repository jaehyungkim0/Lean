import PrimeFiltration.PeriodSchedulerInitial
import PrimeFiltration.PeriodDegreePointCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx Matrix Module NumberField Real

/-- Compute the starting slack using the exact degree point of the whole
written carrier and the integral scale used in the initial forms. -/
noncomputable def periodInitialSlack [Part3.Apps] [Pow2Rule] {n δ : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ) : ℚ :=
  slackOf n δ (writtenIntegralMetricScale x) (writtenDegreePoint T x.2 (writtenLatticeCarrier x)).2

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

theorem periodInitialSlack_near [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) :
    let T := periodMultiplicationTable p (fun j => (A j).image ZMod.val)
    Near (periodInitialSlack T x) (max 1 (log (writtenIntegralMetricScale x) - 2 * U.lat.slopeOfLattice)) := by
  intro T
  let w := (writtenDegreePoint T x.2 (writtenLatticeCarrier x)).2
  have hs := (writtenDegreePoint_spec hz pres size x U.lat hx (writtenSaturatedWhole θ x U.lat hx)).2
  change (w : ℝ) = _ at hs
  rw [writtenSaturatedWhole_read] at hs
  change (w : ℝ) = exp (-(2*n*U.lat.deg)) at hs
  have hn : 0 < n := by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos
  have slope : slopeOf n δ w = U.lat.slopeOfLattice := by
    unfold slopeOf
    rw [hs, log_exp, neg_neg]
    change _ = U.lat.metric.degree U.lat.carrierModule / U.lat.rank
    rw [U.lat.rk_fin]
    push_cast
    change 2 * (n : ℝ) * U.lat.deg / (2 * (n : ℝ) * δ) = U.lat.deg / (δ : ℝ)
    rw [mul_div_mul_left _ _ (by positivity : (2 * (n : ℝ)) ≠ 0)]
  let a := max 1 (log (writtenIntegralMetricScale x) - 2 * slopeOf n δ w)
  have near : Near (periodInitialSlack T x) a :=
    simeq_spec (one_pos.trans_le (le_max_left ..))
  have eq : a = max 1 (log (writtenIntegralMetricScale x) - 2 * U.lat.slopeOfLattice) := by
    dsimp only [a]
    rw [slope]
  exact eq ▸ near

end PrimeFiltration.OneField
