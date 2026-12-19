import PrimeFiltration.PeriodSchedulerSettingCost
import PrimeFiltration.PeriodSchedulerCallTheta
import PrimeFiltration.PeriodTableauLowRankCost
import QL.P01.Counts.Sizes.Stages

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot QL.Shape QL.Square Real

/-- The numerical scheduler scale is polynomial in the unary conductor,
field degree, and enumeration room. -/
theorem periodSchedulerTheta_bounded {Γ : Ctx} {p n δ : Γ.ι → ℕ} {η : Γ.ι → ℚ}
    (hp : PBd Γ p) (hn : PBd Γ n)
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i), δ i, η i))
    (space : Roomy Γ δ fun i => (periodSchedulerSetting (ok i)).D) :
    PBd Γ fun i => periodSchedulerTheta (p i) (n i) (δ i) (η i) := by
  let N i := periodCalibration (p i) (n i)
  let D i := (periodSchedulerSetting (ok i)).D
  let X i := N i * room (δ i) (2 * D i)
  have boosts : PBd Γ fun i => periodCalibrationBoost (p i) := space.of_le fun i => by
    have base : 0 < 2^20 * p i * (n i)^2 := by
      by_contra! z
      have hz := Nat.eq_zero_of_le_zero z
      exact (ok i).one_le.not_gt (show periodCalibration (p i) (n i) < 1 by
        unfold periodCalibration
        rw [hz, zero_mul]
        decide)
    refine (Nat.le_mul_of_pos_left _ base).trans
      ((periodCalibration_le_schedulerD (ok i)).trans ?_)
    unfold room
    exact (by omega : D i ≤ 2*D i+2).trans (Nat.le_self_pow (pow_ne_zero _ (by
      have dd := (ok i).two_le
      omega)) _)
  have hN : PBd Γ N := (((PBd.const (2^20)).mul hp).mul (hn.pow 2)).mul boosts
  have hX : PBd Γ X := hN.mul space
  refine ((PBd.const 4).mul ((hX.pow 2).pow Const.CTheta)).of_le fun i => ?_
  have h : N i * (2 * DOf (N i) (δ i) (η i) + 1) ^ δ i ^ 2 ≤ X i := by
    unfold X room
    change N i * (2 * D i + 1) ^ δ i ^ 2 ≤ N i * (2 * D i + 2) ^ δ i ^ 2
    gcongr
    omega
  have le := Approx.thetaOf_le_pow (ok i) h
  exact_mod_cast le

theorem periodSchedulerCallTheta_bounded {Γ : Ctx} {p n δ : Γ.ι → ℕ} {η : Γ.ι → ℚ}
    (hp : PBd Γ p) (hn : PBd Γ n)
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i), δ i, η i))
    (space : Roomy Γ δ fun i => (periodSchedulerSetting (ok i)).D) :
    PBd Γ fun i => periodSchedulerCallTheta (p i) (n i) (δ i) (η i) :=
  (periodSchedulerTheta_bounded hp hn ok space).of_le fun _ => Nat.div_le_self ..

/-- The sketch batch in a well-formed improvement request is polynomially
bounded by the written room. -/
theorem periodSchedulerBatch_poly {Γ : Ctx} {p n δ g j : Γ.ι → ℕ} {η : Γ.ι → ℚ}
    (hp : PBd Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg : Poly Γ g) (hj : PolyU Γ j)
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i), δ i, η i))
    (space : Roomy Γ δ fun i => (periodSchedulerSetting (ok i)).D)
    (pp : ∀ i, 0 < p i) (np : ∀ i, 0 < n i) (gle : ∀ i, g i ≤ δ i)
    (four : ∀ i, 4 ≤ 2*j i) (cols : ∀ i, 2*j i ≤ (periodSchedulerSetting (ok i)).D) :
    PolyU Γ fun i => sketchBatchSize (n i) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i)) := by
  refine PolyU.of_bd (tableauBatch_poly hn.toPoly hδ hg hj.toPoly gle)
    ((periodSchedulerCallTheta_bounded hp hn.bd ok space).of_le fun i => ?_)
  have budget := (periodSchedulerCallTheta_budget (g := g i) (ok i) (pp i) (np i) (four i) (cols i)).sketch
  let b := sketchBatchSize (n i) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i))
  let r := writtenShapeRank ((2*j i) • ω (δ i) (g i))
  let c := cLow (δ i)
  have cut : (1 : ℝ) ≤ tableauRoundCount r c := by
    exact_mod_cast (Nat.succ_pos (48*r*(c+1)).log2)
  have sq : b ≤ b^2 := Nat.le_self_pow (by decide : 2 ≠ 0) b
  have bound : (b : ℝ)^2 ≤ 6 * (tableauRoundCount r c : ℝ) * (b : ℝ)^2 + 1 := by
    have le := mul_le_mul_of_nonneg_right cut (sq_nonneg (b : ℝ))
    nlinarith
  have step : (b : ℝ) ≤ (b : ℝ)^2 := by exact_mod_cast sq
  exact_mod_cast (step.trans (bound.trans budget))

end PrimeFiltration.OneField
