import PrimeFiltration.PeriodSchedulerRoot
import PrimeFiltration.PeriodSchedulerBudgets
import PrimeFiltration.PeriodSquareEvents

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Square Module NumberField Matrix
open scoped ENNReal

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

/-- With the ideal Gaussian laws, the scheduler's square-root handler
has a finite expected cost bounded in its path count. -/
theorem periodSchedulerRoot_retry_events [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℝ} {Θ : ℚ} (P : Setting Const.boot (periodCalibration p n) δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (ν : Shape δ) (children : (a : Path ν ν) → WrittenNormalizedMajorant n (writtenShapeRank a.shape))
    (valid : (periodComputedShapeModel P calibration hz pres size realField U x hx v₀).RootOk ⟨ν,children⟩) :
    let m := Fintype.card (Path ν ν)
    (Alg.retry (periodSchedulerRoot p (writeCells A) x ν children)).events gauss ≤
      2 * (1 + (1 + m * (1 + ((m + 2 : ℕ) * 2 + 1)))) := by
  intro m
  let D := periodSchedulerSamplingRank n δ P.D
  have cap (a : Path ν ν) : writtenShapeRank a.shape * n ≤ D :=
    periodSchedulerSamplingRank_le (D := P.D) ((cols_shape_le a).trans
      (valid.2.1.trans (Nat.le_mul_of_pos_left _ two_pos)))
  have fail := (periodSchedulerRoot_spec P calibration hz pres size realField U x hx v₀
    ν children cap ⊤ valid).2
  have cost : (periodSchedulerRoot p (writeCells A) x ν children).events gauss ≤
      1 + m * (1 + ((m + 2 : ℕ) * 2 + 1)) :=
    writtenSquare_events p (writeCells A) x _ _ _ _ gauss
  exact events_retry_half cost (fail.trans (by norm_num))

end PrimeFiltration.OneField
