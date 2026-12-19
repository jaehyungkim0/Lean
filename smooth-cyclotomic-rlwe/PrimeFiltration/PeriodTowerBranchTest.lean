import PrimeFiltration.PeriodTowerFirstTerm
import PrimeFiltration.PeriodTowerThreshold
import PrimeFiltration.PeriodDegreePointCost

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Decide the branch from the exact rational degree point of the first
child term. -/
def periodTowerHighTest (p n : ℕ) (x : ℚ) (point : ℕ × ℚ) : Bool :=
  decide (point.2 * (x * (2*(p : ℚ))^8)^(n*point.1) < 1)

theorem periodTowerHighTest_poly {Γ : Ctx} {p n : Γ.ι → ℕ} {x : Γ.ι → ℚ} {point : Γ.ι → ℕ × ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hx : Poly Γ x) (hw : Poly Γ point)
    (hr : PolyU Γ fun i => (point i).1) :
    Poly Γ fun i => periodTowerHighTest (p i) (n i) (x i) (point i) := by
  unfold periodTowerHighTest
  let twoP := (Poly.const 2).rat_mul hp.rat_natCast
  refine ((hw.snd.rat_mul ?_).rat_lt (Poly.const 1)).decide
  exact (hx.rat_mul (twoP.rat_pow (Poly.un_const 8))).rat_pow (hn.un_mul hr)

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodTowerHighTest_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (U : HermitianLattice F (Fin δ)) (y : WrittenLattice n δ) (hy : IsEncodingOf θ y U)
    (Y : WrittenSaturated θ U) (pos : ⊥ < Y.read) {x : ℚ} (x0 : 0 < x) :
    let T := periodMultiplicationTable p (fun k => (A k).image ZMod.val)
    periodTowerHighTest p n x (writtenDegreePoint T y.2 Y.1) = true ↔
      Real.log (x : ℝ)/2 + 4*Real.log (2*(p : ℝ)) < U.degree.slope ⊥ Y.read := by
  intro T
  let point := writtenDegreePoint T y.2 Y.1
  have h := writtenDegreePoint_spec hz pres size y U hy Y
  change point.1 = moduleRank Y.read.1 ∧
    (point.2 : ℝ) = Real.exp (-(2 * n * U.metric.degree Y.read.1)) at h
  have r : 0 < point.1 := by
    rw [h.1]
    change 0 < U.degree.rk Y.read
    have e := U.degree.rk_strictMono pos
    rwa [U.degree.rk_bot] at e
  have nn : 0 < n := by simpa only [finrank_eq_card_basis θ, Fintype.card_fin] using
    (finrank_pos (R := ℚ) (M := F))
  change periodTowerHighTest p n x point = true ↔ _
  unfold periodTowerHighTest
  rw [decide_eq_true_eq, periodTowerFirstSlope_test (Fact.out : p.Prime).pos nn r x0 h.2,
    U.degree_slope_bot, h.1]
  rfl

end PrimeFiltration.OneField
