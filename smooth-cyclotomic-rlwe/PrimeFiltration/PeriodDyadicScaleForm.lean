import PrimeFiltration.PeriodDyadicComparedCycles
import QL.P01.Approx.Kit

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Module NumberField Matrix
open scoped MatrixOrder

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 3600000 in
/-- The fundamental-shape root supplies the scaled integral form needed
for the relative lift, including the independent logarithmic scale bound. -/
theorem periodDyadicEnding_scaleForm {η : ℚ} (h : ParOk (periodCalibration p n, δ, η))
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :
    let P := periodSchedulerSetting h
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let R := periodDyadicSchedulerKit θ U.lat p (periodCalibration p n) P.M (periodSchedulerTheta p n δ η) T x
    let X := periodDyadicComparisonModel P (periodSchedulerSetting_cQ h) hz pres size realField U x hx v₀
    ∀ (O C : R.Tab P.D) (W : List R.Sub),
      X.Inv O C W (η / (4*tau δ)) → X.Roots C →
      let ν := ω δ 1
      let m := (decodeWeylMajorant θ ⟨ν,C.get ν⟩).2
      let G := m.φ.submatrix (SST.oneEquiv (two_pos.trans_le h.two_le)).symm
        (SST.oneEquiv (two_pos.trans_le h.two_le)).symm
      0 < m.s ∧ U.lat.IsIntegralForm G ∧
        TotLe (((3 / 10 * m.s : ℚ) : F) • U.T) ((δ : F) • G) ∧
        TotLe ((δ : F) • G) ((m.s : F) • U.T) ∧
        Real.log (m.s : ℝ) ≤ 2 * U.lat.polygonOf (chainOf WrittenSaturated.read W) 1 +
          1 + 4 * theta0 (periodCalibration p n) + Const.boot.Cc * δ ^ 2 := by
  intro P T R X O C W inv roots ν m G
  have hδ : 0 < δ := two_pos.trans_le h.two_le
  have reduced : ν.IsReduced := isReduced_ω h.two_le
  have col : ν.cols = 1 := cols_ω one_pos (one_le_two.trans h.two_le)
  have nz : ν ≠ 0 := by
    intro zero
    rw [zero, cols_zero] at col
    omega
  have small : 2 * ν.cols ≤ P.D := by
    rw [col]
    have := P.M_pos
    have := P.M_le_D
    have := P.mc_bound Const.boot_good
    have := (P.large Const.boot_good).mc_le
    have := P.two_le_δ
    omega
  have major : (U.weylN ν).IsMajorized m := inv.family ν reduced nz (by omega)
  have compare : PeriodRootComparison θ U (ν := ν) (C.get ν) := (roots ν reduced nz small).2
  have congr : dimV ν = δ := by
    rw [dimV_eq_card, Fintype.card_congr (SST.oneEquiv hδ), Fintype.card_fin]
  let e := (SST.oneEquiv hδ).symm
  have metric : (U.weylN ν).T.submatrix e e = U.T := by
    change (ssForm (ω δ 1) U.T).submatrix e e = U.T
    rw [ssForm_ω_one hδ, Matrix.submatrix_submatrix]
    simp [e]
  have sub {B D : Matrix (SST ν) (SST ν) F} (le : TotLe B D) :
      TotLe (B.submatrix e e) (D.submatrix e e) := fun v => by
    simpa only [← submatrix_map] using submatrix_mono (le v) e
  let l : F := ((3/10*m.s : ℚ) : F)
  let u : F := m.s
  have fd : (((δ : F) • m.φ).submatrix e e) = (δ : F) • G := rfl
  have sd (s : F) : (s • (U.weylN ν).T).submatrix e e = s • U.T := by
    change s • (U.weylN ν).T.submatrix e e = s • U.T
    rw [metric]
  have lo : TotLe (l • U.T) ((δ : F) • G) := by
    rw [← sd l, ← fd]
    have hLo : TotLe (l • (U.weylN ν).T) ((dimV ν : F) • m.φ) := compare.1
    rw [congr] at hLo
    exact sub hLo
  have hi : TotLe ((δ : F) • G) (u • U.T) := by
    rw [← fd, ← sd u]
    have hHi : TotLe ((dimV ν : F) • m.φ) (u • (U.weylN ν).T) := compare.2
    rw [congr] at hHi
    exact sub hHi
  refine ⟨major.s_pos, U.isIntegralForm_of_weyl_one hδ major.integral,lo,hi,?_⟩
  have critical := (cast_astar (P := P) ▸ inv.slack).le_one
  rw [Model.H_of_isReduced reduced] at critical
  exact critical

end PrimeFiltration.OneField
