import PrimeFiltration.PeriodSchedulerCycles
import QL.P01.WeylLattice.Duality

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField Real
open scoped MatrixOrder

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 2200000 in
/-- The rebuilt root forms certify the polygon of the actual written chain. -/
theorem periodSchedulerCertificate [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (periodCalibration p n, δ, η))
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :
    let P := periodSchedulerSetting h
    let Θ := periodSchedulerTheta p n δ η
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let R := periodSchedulerKit θ U.lat p (periodCalibration p n) P.M Θ T x
    let X := periodComputedShapeModel P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
    ∀ (O C : R.Tab P.D) (W : List R.Sub),
      X.Inv O C W (η / (4*tau δ)) → X.Roots C →
      Certificate U.lat (chainOf WrittenSaturated.read W) (3/16 * η) P.mc
        (fun g => (decodeWeylMajorant θ ⟨_, C.get (P.mc • ω δ g.1)⟩).2.φ) := by
  intro P Θ T R X O C W inv roots
  have mcPos : 0 < P.mc := (pow_pos (two_pos.trans_le P.two_le_δ) 2).trans_le
    (P.mc_bound Const.boot_good).2
  have shape (g : Inner δ) : 2*(P.mc • ω δ g.1).cols ≤ P.D := by
    rw [cols_smul, cols_ω g.2 g.1.2.le, mul_one]
    have m := (P.large Const.boot_good).mc_le
    linarith [P.M_le_D]
  let ms (g : Inner δ) : MForm F (SST (P.mc • ω δ g.1)) := (decodeWeylMajorant θ ⟨_, C.get (P.mc • ω δ g.1)⟩).2
  have r (g : Inner δ) := (isReduced_ω g.1.2).smul P.mc
  have ne (g : Inner δ) := smul_ω_ne_zero mcPos g.2 g.1.2.le
  have major (g : Inner δ) : (U.weylN (P.mc • ω δ g.1)).IsMajorized (ms g) :=
    inv.family _ (r g) (ne g) (le_trans (by omega) (shape g))
  have scaled (g : Inner δ) : (ms g).G =
      ((ms g).s : F) • (U.weylN (P.mc • ω δ g.1)).T :=
    roots _ (r g) (ne g) (shape g)
  refine {
    two_le := P.two_le_δ
    bot := inv.bot
    top := inv.top
    η_pos := by have := P.η_pos; positivity
    η_le := by linarith [P.η_le_one]
    one_le := mcPos
    integral := fun g => U.lat_weyl _ ▸ (major g).integral
    le := ?_ }
  intro g v
  have bound : (ms g).logBound ≤
      2 * P.mc * (U.lat.polygonOf (chainOf WrittenSaturated.read W) g.1 + 3/16*η) := by
    have slack := (cast_astar (P := P) ▸ inv.slack).le_mc Const.boot_good g.2 g.1.2
    rw [Model.H_of_isReduced (r g)] at slack
    exact slack
  let ν := P.mc • ω δ g.1
  let G := (ssForm ν U.T).map v
  have pos : 0 ≤ G := ((U.weyl ν).pos v).posSemidef.nonneg
  change (ms g).φ.map v ≤ exp (2 * P.mc * (U.lat.polygonOf _ _ + 3/16*η)) • _
  rw [← U.lat_weyl, (U.weyl ν).over v]
  have eq : (ms g).G.map v = exp (ms g).logBound • G := by
    rw [scaled, map_smul_ringHom, map_ratCast, (major g).exp_logBound]
    rfl
  exact ((major g).le v).trans (eq.trans_le (smul_le_smul_of_nonneg_right (exp_le_exp.2 bound) pos))

end PrimeFiltration.OneField
