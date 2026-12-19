import PrimeFiltration.PrimePowerTowerQuality
import PrimeFiltration.PrimePowerRelativeLiftWritten
import PrimeFiltration.PeriodTowerFormReply

namespace PrimeFiltration

open QL QL.RankTwo Matrix Module NumberField OneField
open scoped MatrixOrder

/-- The low-slope branch yields a correct upper-field form. The clearing
factor can be any positive integer bounded by the square of the conductor. -/
theorem primePowerTowerFormReply
    {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
    [IsTotallyReal L] [Algebra F L] {d u m p n c : ℕ}
    (q : Query L) (b : Basis (Fin (2*d)) F (Fin 2 → L))
    (abs : Basis (Fin u) ℚ L) (hm : 0 < m) (hn : 0 < n) (nm : n ≤ m)
    (degree : finrank F L = d) (dp : d ≤ p) (c0 : 0 < c) (cm : c ≤ m^2)
    (basisInt : ∀ i, IsIntegral ℤ (abs i))
    (dualInt : ∀ i, IsIntegral ℤ ((c : L) * abs.traceDual i))
    (R H : Matrix (Fin (2*d)) (Fin (2*d)) F) (inj : Function.Injective R.mulVec)
    {a : ℝ} (a0 : 0 < a)
    (scale : Real.log a ≤ 2*(q.kappa + 4*Real.log (2*(m : ℝ))) +
      1 + 4*theta0 (primePowerCalibration p m n) + Const.boot.Cc * (2*(d : ℝ))^2)
    (integral : ((periodRelativeRestriction b q.lat q.gram (plane_over q.r_pos q.t)).pull R inj).IsIntegralForm H)
    (lo : ∀ v : Place F, (3/10*(a/(2*d))) • (Rᵀ * (periodRelativeTraceGram b q.gram * R)).map v ≤ H.map v)
    (hi : ∀ v : Place F, H.map v ≤ (a/(2*d)) • (Rᵀ * (periodRelativeTraceGram b q.gram * R)).map v) :
    q.IsForm (primePowerTowerQuality m p : ℚ)
      ((2 : L) • periodRelativeLiftForm b abs c (R⁻¹ᵀ * (H * R⁻¹))) := by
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
  obtain ⟨intEntry,_,cmp⟩ := periodRelativeLift_rankTwo b abs c c0 q.gram
    (totPos_gram q.r_pos q.t) det H' (div_pos a0 (by positivity : 0 < (2 : ℝ)*(d : ℝ))) basisInt dualInt H'int
    (fun v => (transport v).1) (fun v => (transport v).2)
  let HH := (2 : L) • periodRelativeLiftForm b abs c H'
  have lower : TotLe (((1/3 : ℚ) : L) • q.gram) HH := fun v => by
    rw [map_smul_ringHom]
    have coeff : v (((1/3 : ℚ) : L)) = (1/3 : ℝ) := by
      rw [map_ratCast]; norm_num
    rw [coeff]
    exact (cmp v).1
  have quality : 2 * (a / (2*d)) * ((c : ℝ)^2 / (finrank F L : ℝ)) ≤
      (primePowerTowerQuality m p : ℝ) * q.x := by
    rw [degree]
    exact primePowerTowerQuality_covers hm hn nm d0 dp c0 cm (by exact_mod_cast one_pos.trans_le q.one_le_x) a0 scale
  have upper : TotLe HH (((((primePowerTowerQuality m p : ℕ) : ℚ) * q.x : ℚ) : L) • q.gram) := fun v => by
    have h := (cmp v).2
    have s : (2 * (a / (2*d)) * ((c : ℝ)^2 / (finrank F L : ℝ))) • q.gram.map v ≤
        ((primePowerTowerQuality m p : ℝ) * q.x) • q.gram.map v := by
      rw [Matrix.le_iff, ← sub_smul]
      exact (totPos_gram q.r_pos q.t v).posSemidef.smul (sub_nonneg.2 quality)
    rw [map_smul_ringHom v (↑((primePowerTowerQuality m p : ℚ) * q.x)) q.gram]
    have coeff : v (((((primePowerTowerQuality m p : ℕ) : ℚ) * q.x : ℚ) : L)) =
        (primePowerTowerQuality m p : ℝ) * q.x := by simp
    rw [coeff]
    have h' : HH.map v ≤ (2 * (a / (2 * d)) * ((c : ℝ)^2 / (finrank F L : ℝ))) • q.gram.map v := by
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


/-- Write the lifted form with the scaled normalized trace-dual rows
of the upper basis. -/
noncomputable def primePowerTowerFormWrite {n m d : ℕ} (p : ℕ)
    (T : Fin m → Fin m → Fin m → ℚ) (U : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin m) (Fin n) ℚ) (P : Matrix (Fin (d*n)) (Fin m) ℚ)
    (R H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ)) :
    Matrix (Fin 2) (Fin 2) (Fin m → ℚ) :=
  primePowerRelativeLiftWritten T U E P ((p : ℚ) • primePowerSharpRows T)
    (primePowerWrittenFormUnpull U R H)

theorem primePowerTowerFormWrite_spec {n m d : ℕ}
    {K : Type} [Field K] [NumberField K] {F L : IntermediateField ℚ K}
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L} (incl : F ≤ L)
    {T : Fin m → Fin m → Fin m → ℚ} {U : Fin n → Fin n → Fin n → ℚ}
    {E : Matrix (Fin m) (Fin n) ℚ}
    (hT : IsMultiplicationTable β T) (hU : IsMultiplicationTable α U)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion incl (α j)) i)
    (hOne : α.equivFun.symm (fun i => (primePowerUnitRow U i : ℚ)) = 1)
    (p : ℕ) (ids : Fin d → Fin m) (R H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ))
    (inj : Function.Injective (R.map α.equivFun.symm).mulVec) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    ∀ (b : Basis (Fin d) F L), (∀ j, b j = β (ids j)) →
      let P := periodRelativeFrameInv (periodRelativeBlocks T E) ids
      let I := (R.map α.equivFun.symm)⁻¹
      (primePowerTowerFormWrite p T U E P R H).map β.equivFun.symm =
        (2 : L) • periodRelativeLiftForm (periodRelativePlaneBasis b) β (p*m)
          (Iᵀ * (H.map α.equivFun.symm * I)) := by
  intro b sel P I
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  have dual (i : Fin m) :
      β.equivFun.symm (((p : ℚ) • primePowerSharpRows T) i) = ((p*m : ℕ) : L) * β.traceDual i := by
    change β.equivFun.symm ((p : ℚ) • primePowerSharpRows T i) = _
    rw [map_smul, primePowerSharpRows_eq hT, smul_smul, Rat.smul_def,
      Nat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
  unfold primePowerTowerFormWrite
  rw [primePowerRelativeLiftWritten_spec incl hT hU hE (p*m) dual ids _ b sel,
    primePowerWrittenFormUnpull_spec hU hOne R H inj]

theorem primePowerTowerFormWrite_poly {Γ : Ctx} {p n m d : Γ.ι → ℕ}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {U : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ}
    {P : ∀ i, Matrix (Fin (d i*n i)) (Fin (m i)) ℚ}
    {R H : ∀ i, Matrix (Fin (2*d i)) (Fin (2*d i)) (Fin (n i) → ℚ)}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d)
    (hT : Poly Γ T) (hU : Poly Γ U) (hE : Poly Γ E) (hP : Poly Γ P)
    (hR : Poly Γ R) (hH : Poly Γ H) :
    Poly Γ fun i => primePowerTowerFormWrite (p i) (T i) (U i) (E i) (P i) (R i) (H i) := by
  have dual := primePowerSharpRows_poly hm hT
  have clear : Poly Γ fun i => (p i : ℚ) • primePowerSharpRows (T i) := by
    let em := PolyEnum.fin hm
    apply Poly.lam em
    apply Poly.lam em.weaken
    exact hp.weaken.weaken.rat_natCast.rat_mul
      ((dual.weaken.weaken.app Poly.var.weaken).app Poly.var)
  exact primePowerRelativeLiftWritten_poly hn hm hd hT hU hE hP clear
    (primePowerWrittenFormUnpull_poly hn ((Poly.un_const 2).un_mul hd) hU hR hH)

end PrimeFiltration
