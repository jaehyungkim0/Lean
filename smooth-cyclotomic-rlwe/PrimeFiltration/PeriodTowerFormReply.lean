import PrimeFiltration.PeriodFormUnpullSemantic
import PrimeFiltration.PeriodRelativeLiftRankTwo
import PrimeFiltration.PeriodRelativeRestriction
import PrimeFiltration.PeriodTowerQuality
import QL.P01.RankTwoOracle.Basic

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix Module NumberField
open scoped MatrixOrder

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
    [IsTotallyReal L] [Algebra F L] {d m : ℕ}

/-- The child form yields a correct rank-two oracle reply once its first
slope bounds the terminal scale. -/
theorem periodTowerFormReply (q : Query L) (b : Basis (Fin (2*d)) F (Fin 2 → L))
    (abs : Basis (Fin m) ℚ L) {p n B : ℕ} (hp : 2 < p) (hn : 0 < n) (np : n ≤ p)
    (degree : finrank F L = d) (db : d ≤ B) (pb : periodTowerPrimeBound p ≤ B)
    (basisInt : ∀ i, IsIntegral ℤ (abs i))
    (dualInt : ∀ i, IsIntegral ℤ ((p : L) * abs.traceDual i))
    (R H : Matrix (Fin (2*d)) (Fin (2*d)) F) (inj : Function.Injective R.mulVec)
    {a : ℝ} (a0 : 0 < a)
    (scale : Real.log a ≤ 2*(q.kappa + 4*Real.log (2*(p : ℝ))) +
      1 + 4*theta0 (periodCalibration p n) + Const.boot.Cc * (2*(d : ℝ))^2)
    (integral : ((periodRelativeRestriction b q.lat q.gram (plane_over q.r_pos q.t)).pull R inj).IsIntegralForm H)
    (lo : ∀ v : Place F, (3/10*(a/(2*d))) • (Rᵀ * (periodRelativeTraceGram b q.gram * R)).map v ≤ H.map v)
    (hi : ∀ v : Place F, H.map v ≤ (a/(2*d)) • (Rᵀ * (periodRelativeTraceGram b q.gram * R)).map v) :
    q.IsForm (periodTowerQuality p B : ℚ)
      ((2 : L) • periodRelativeLiftForm b abs p (R⁻¹ᵀ * (H * R⁻¹))) := by
  let H' := R⁻¹ᵀ * (H * R⁻¹)
  let N := periodRelativeRestriction b q.lat q.gram (plane_over q.r_pos q.t)
  have d0 : 0 < d := degree ▸ (show 0 < finrank F L from finrank_pos)
  have rPlane : q.lat.rank = 2 := by
    change finrank L q.lat.span = 2
    rw [HermitianLattice.Full.span_eq, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin]
  have rN : N.rank = 2*d := by
    rw [show N.rank = _ from periodRelativeRestriction_rank b q.lat q.gram (plane_over q.r_pos q.t),
      degree, rPlane, Nat.mul_comm]
  let : N.Full := ⟨Submodule.eq_top_of_finrank_eq (rN.trans (by rw [finrank_fintype_fun_eq_card, Fintype.card_fin]))⟩
  have H'int (x y : Fin 2 → L) (hx : ∀ i, IsIntegral ℤ (x i)) (hy : ∀ i, IsIntegral ℤ (y i)) :
      IsIntegral ℤ (b.equivFun x ⬝ᵥ H' *ᵥ b.equivFun y) :=
    periodFormUnpull_integral N R H inj integral _ (by exact (equivFun_mem_resMod b).2 ((mem_plane q.r_pos q.t).2 hx))
      _ (by exact (equivFun_mem_resMod b).2 ((mem_plane q.r_pos q.t).2 hy))
  have det : q.gram.det = 1 := by
    unfold Query.gram RankTwo.gram
    rw [Matrix.det_fin_two]
    change (q.r : L) * ((q.r : L) * q.t^2 + (q.r : L)⁻¹) -
      (-((q.r : L) * q.t)) * (-((q.r : L) * q.t)) = 1
    have r0 : (q.r : L) ≠ 0 := Rat.cast_ne_zero.2 q.r_pos.ne'
    field_simp [r0]
    ring
  have transport v := periodFormUnpull_order R (periodRelativeTraceGram b q.gram) H inj v (lo v) (hi v)
  obtain ⟨intEntry,_,cmp⟩ := periodRelativeLift_rankTwo b abs p (by omega) q.gram
    (totPos_gram q.r_pos q.t) det H' (div_pos a0 (by positivity : 0 < (2 : ℝ)*(d : ℝ))) basisInt dualInt H'int
    (fun v => (transport v).1) (fun v => (transport v).2)
  let HH := (2 : L) • periodRelativeLiftForm b abs p H'
  have lower : TotLe (((1/3 : ℚ) : L) • q.gram) HH := fun v => by
    rw [map_smul_ringHom]
    have coeff : v (((1/3 : ℚ) : L)) = (1/3 : ℝ) := by
      rw [map_ratCast]; norm_num
    rw [coeff]
    exact (cmp v).1
  have quality : 2 * (a / (2*d)) * ((p : ℝ)^2 / (finrank F L : ℝ)) ≤
      (periodTowerQuality p B : ℝ) * q.x := by
    rw [degree]
    exact periodTowerQuality_covers hp hn np d0 db pb (by exact_mod_cast one_pos.trans_le q.one_le_x) a0 scale
  have upper : TotLe HH (((((periodTowerQuality p B : ℕ) : ℚ) * q.x : ℚ) : L) • q.gram) := fun v => by
    have h := (cmp v).2
    have s : (2 * (a / (2*d)) * ((p : ℝ)^2 / (finrank F L : ℝ))) • q.gram.map v ≤
        ((periodTowerQuality p B : ℝ) * q.x) • q.gram.map v := by
      rw [Matrix.le_iff, ← sub_smul]
      exact (totPos_gram q.r_pos q.t v).posSemidef.smul (sub_nonneg.2 quality)
    rw [map_smul_ringHom v (↑((periodTowerQuality p B : ℚ) * q.x)) q.gram]
    have coeff : v (((((periodTowerQuality p B : ℕ) : ℚ) * q.x : ℚ) : L)) =
        (periodTowerQuality p B : ℝ) * q.x := by simp
    rw [coeff]
    have h' : HH.map v ≤ (2 * (a / (2 * d)) * ((p : ℝ)^2 / (finrank F L : ℝ))) • q.gram.map v := by
      simpa only [mul_assoc] using h
    exact h'.trans s
  refine ⟨HermitianLattice.isIntegralForm_iff.2 ⟨lower.totPos ?_,?_⟩, lower, upper⟩
  · intro v
    rw [map_smul_ringHom]
    have coeff : v (((1/3 : ℚ) : L)) = (1/3 : ℝ) := by
      rw [map_ratCast]; norm_num
    rw [coeff]
    exact (totPos_gram q.r_pos q.t v).smul (by norm_num)
  · intro x hx y hy
    change IsIntegral ℤ (x ⬝ᵥ HH *ᵥ y)
    simp only [dotProduct, mulVec]
    exact IsIntegral.sum _ fun i _ => ((mem_plane q.r_pos q.t).1 hx i).mul
      (IsIntegral.sum _ fun j _ => (intEntry i j).mul ((mem_plane q.r_pos q.t).1 hy j))

end PrimeFiltration.OneField
