import PrimeFiltration.SmoothTotientSchedulerCycles
import QL.P01.WeylLattice.Duality

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField Real OneField
open scoped MatrixOrder

variable {p cap n δ : ℕ} {K : Type} [Field K] [NumberField K]
    {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F}
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ} [IsTotallyReal F]

set_option maxHeartbeats 2200000 in
/-- The rebuilt root forms certify the polygon of the actual written chain. -/
theorem smoothSchedulerCertificate [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (primePowerCalibration cap p (n+1), δ, η))
    (row : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (((n+1)*p : ℕ) : ℝ))
    (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :
    let P := setting h
    let Θ := thetaOf (primePowerCalibration cap p (n+1)) δ P.D
    let R := smoothSchedulerKit θ U.lat ((n+1)*p) (primePowerCalibration cap p (n+1)) P.M Θ T one x
    let X := smoothSchedulerComparisonModel (p := p) P rfl row B hB hT one hOne U x hx v₀
    ∀ (O C : R.Tab P.D) (W : List R.Sub),
      X.Inv O C W (η / (4*tau δ)) → X.Roots C →
      Certificate U.lat (chainOf WrittenSaturated.read W) (3/16 * η) P.mc
        (fun g => (decodeWeylMajorant θ ⟨_, C.get (P.mc • ω δ g.1)⟩).2.φ) := by
  intro P Θ R X O C W inv roots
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
    (roots _ (r g) (ne g) (shape g)).1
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
    have reduced : X.H O C (P.mc • ω δ g.1) = X.lb (C.get (P.mc • ω δ g.1)) :=
      ite_eq_left (r g)
    rw [reduced] at slack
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

set_option maxHeartbeats 3600000 in
/-- The fundamental-shape root supplies the scaled integral form needed
for the relative lift, including the independent logarithmic scale bound. -/
theorem smoothEnding_scaleForm [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {η : ℚ} (h : ParOk (primePowerCalibration cap p (n+1), δ, η))
    (row : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (((n+1)*p : ℕ) : ℝ))
    (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :
    let P := setting h
    let N := primePowerCalibration cap p (n+1)
    let R := smoothSchedulerKit θ U.lat ((n+1)*p) N P.M (thetaOf N δ P.D) T one x
    let X := smoothSchedulerComparisonModel (p := p) P rfl row B hB hT one hOne U x hx v₀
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
          1 + 4 * theta0 (primePowerCalibration cap p (n+1)) + Const.boot.Cc * δ ^ 2 := by
  intro P N R X O C W inv roots ν m G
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
  have eq : X.H O C (ω δ 1) = X.lb (C.get ν) := ite_eq_left reduced
  rw [eq] at critical
  exact critical

end PrimeFiltration
