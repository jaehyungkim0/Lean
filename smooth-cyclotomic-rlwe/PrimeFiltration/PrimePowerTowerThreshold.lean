import PrimeFiltration.PrimePowerTowerLine
import PrimeFiltration.PrimePowerCovolume
import PrimeFiltration.PeriodTowerBranchTest

namespace PrimeFiltration

open QL QL.P01 Matrix Module NumberField OneField

/-- The relative slope shift is bounded by the logarithm of the ambient
conductor at every prime-power tower step. -/
theorem primePowerRelativeCovolShift_le {p a : ℕ} [hp : Fact p.Prime] {K : Type}
    [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (odd : 2 < p) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F L : IntermediateField ℚ K) [IsTotallyReal F] :
    periodRelativeCovolShift F L ≤ Real.log ((p ^ (a + 1) : ℕ) : ℝ) := by
  let m := p ^ (a + 1)
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have degree : finrank ℚ L ≤ m := by
    have le : finrank ℚ L ≤ finrank ℚ K := by
      rw [← finrank_mul_finrank ℚ L K]
      exact Nat.le_mul_of_pos_right _ finrank_pos
    exact le.trans ((IsCyclotomicExtension.Rat.finrank m K).le.trans (Nat.totient_le _))
  have p_le_m : p ≤ m := Nat.le_self_pow (Nat.succ_ne_zero a) _
  have logP := Real.log_le_log (Nat.cast_pos.mpr hp.out.pos) (Nat.cast_le.mpr p_le_m)
  have logL := Real.log_le_log (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := L)))
    (Nat.cast_le.mpr degree)
  have upper : Real.log (intCovol F) / finrank ℚ F ≤ (1/2 : ℝ) * Real.log p := by
    have h := Real.log_le_log intCovol_pos (primePowerIntegerCovol_le odd root F)
    rw [Real.log_pow, Real.log_sqrt (Nat.cast_nonneg p)] at h
    rw [div_le_iff₀ (Nat.cast_pos.mpr finrank_pos)]
    nlinarith only [h]
  have lower := periodIntegerCovol_log_lower L
  unfold periodRelativeCovolShift
  change _ ≤ Real.log (m : ℝ)
  linarith

/-- The branch test reads the first slope through its exact rational
degree point and the ambient conductor threshold. -/
theorem primePowerTowerHighTest_spec {m n δ : ℕ} {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (mpos : 0 < m) (hT : IsMultiplicationTable θ T)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (U : HermitianLattice F (Fin δ)) (y : WrittenLattice n δ) (hy : IsEncodingOf θ y U)
    (Y : WrittenSaturated θ U) (pos : ⊥ < Y.read) {x : ℚ} (x0 : 0 < x) :
    periodTowerHighTest m n x (writtenDegreePoint T y.2 Y.1) = true ↔
      Real.log (x : ℝ)/2 + 4*Real.log (2*(m : ℝ)) < U.degree.slope ⊥ Y.read := by
  let point := writtenDegreePoint T y.2 Y.1
  have h := writtenDegreePoint_spec_of_table hT (writtenPeriodDiscriminant_eq_of_table hT B hB) y U hy Y
  change point.1 = moduleRank Y.read.1 ∧
    (point.2 : ℝ) = Real.exp (-(2 * n * U.metric.degree Y.read.1)) at h
  have r : 0 < point.1 := by
    rw [h.1]
    change 0 < U.degree.rk Y.read
    have e := U.degree.rk_strictMono pos
    rwa [U.degree.rk_bot] at e
  have nn : 0 < n := by simpa only [finrank_eq_card_basis θ, Fintype.card_fin] using
    (finrank_pos (R := ℚ) (M := F))
  change periodTowerHighTest m n x point = true ↔ _
  unfold periodTowerHighTest
  rw [decide_eq_true_eq, periodTowerFirstSlope_test mpos nn r x0 h.2, U.degree_slope_bot, h.1]
  rfl

end PrimeFiltration
