import PrimeFiltration.PeriodTowerReplyHeight
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix Module NumberField
open scoped MatrixOrder

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

/-- The positive-degree line gives a common integral denominator and
a bound on its slope at every real place. -/
theorem periodTowerLineHeight (q : Query F) (r1 : 1 ≤ q.r)
    (z : F) {M : ℝ} (tBound : ∀ v : Place F, |v q.t| ≤ M)
    (h : q.IsLine (Submodule.span F {![z,1]})) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ (q.r : ℝ)^(finrank ℚ F) ∧
      IsIntegral ℤ ((D : F) * z) ∧ ∀ v : Place F, |v z| ≤ (q.r : ℝ)^(finrank ℚ F) + M := by
  classical
  let y : Fin 2 → F := ![z,1]
  let S := Submodule.span F {y}
  let Y := q.lat.intersection S
  have ynz : y ≠ 0 := fun e => one_ne_zero (congrFun e 1)
  have ymem : y ∈ Submodule.span F (Y : Set (Fin 2 → F)) := by
    change y ∈ (q.lat.saturatedCut S).span
    rw [q.lat.span_saturatedCut S]
    exact Submodule.mem_span_singleton_self y
  obtain ⟨I,hI,Yeq⟩ := exists_eq_idealLine (q.lat.fg_of_le (q.lat.intersection_le S))
    (q.lat.rk_saturatedCut S |>.trans h.finrank_eq) ymem ynz
  have inPlane (c : F) (hc : c ∈ I) : ∀ i, IsIntegral ℤ ((c • y) i) := by
    have mem : c • y ∈ Y := by
      change c • y ∈ q.lat.intersection S
      rw [Yeq]
      exact smul_mem_idealLine hc _
    exact (mem_plane q.r_pos q.t).1 ((q.lat.intersection_le S) mem)
  have ile : I ≤ (1 : FractionalIdealOf F) := by
    intro c hc
    apply isIntegral_iff_mem_one.1
    simpa [y, Pi.smul_apply, smul_eq_mul] using inPlane c hc 1
  obtain ⟨J,j⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 ile
  let D := Ideal.absNorm J
  have nz : J ≠ ⊥ := FractionalIdeal.coeIdeal_ne_zero.1 (j.trans_ne hI)
  have d0 : 0 < D := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 nz)
  have dn : (D : F) ∈ I :=
    j ▸ (FractionalIdeal.mem_coeIdeal _).2 ⟨_, Ideal.absNorm_mem J, map_natCast ..⟩
  have int : IsIntegral ℤ ((D : F) * z) := by
    simpa [y, Pi.smul_apply, smul_eq_mul] using inPlane _ dn 0
  let r : ℝ := q.r
  let n := finrank ℚ F
  let g (v : Place F) := r * (v z-v q.t)^2 + r⁻¹
  have rge : 1 ≤ r := by dsimp [r]; exact_mod_cast r1
  have rp : 0 < r := one_pos.trans_le rge
  have r1pos : (0 : ℝ) < r^n := pow_pos rp _
  have placeGram (v : Place F) : v (y ⬝ᵥ q.gram *ᵥ y) = g v := by
    unfold Query.gram
    rw [dot_gram]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
      map_add, map_sub,map_div₀,map_mul,map_one,map_ratCast,g,r]
    ring
  have pdeg : Real.exp (-(2*(n : ℝ)*q.lat.metric.degree Y)) =
      (D : ℝ)^2 * ∏ v : Place F, g v := by
    have e := (plane_over q.r_pos q.t).exp_deg_eq (Yeq ▸ isPseudoBasis_idealLine hI ynz)
    have detCalc : (gramOn (RankTwo.gram q.r q.t).bilin (fun _ : Unit => y)).det = y ⬝ᵥ q.gram *ᵥ y := by
      rw [det_unique]
      rfl
    rw [normDet, Fintype.prod_unique, detCalc, ← j, FractionalIdeal.coeIdeal_absNorm, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_natCast, norm_eq_prod] at e
    simpa only [n,D,Y,Query.lat,placeGram] using e
  have dpos : 0 < q.lat.metric.degree Y := q.kappa_nonneg.trans_lt h.lt_deg
  have lt := pdeg.symm.trans_lt (Real.exp_lt_one_iff.2 (by
    have nn : (0 : ℝ) < n := Nat.cast_pos.2 finrank_pos
    exact neg_neg_of_pos (mul_pos (mul_pos two_pos nn) dpos)))
  let f (v : Place F) := r*g v
  have f1 (v : Place F) : 1 ≤ f v := by
    unfold f g
    rw [mul_add, mul_inv_cancel₀ rp.ne']
    exact le_add_of_nonneg_left (by positivity)
  have pp : (∏ v : Place F, f v) = r^n * ∏ v : Place F, g v := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_place, n]
  have combined : (D : ℝ)^2 * ∏ v : Place F, f v ≤ r^n := by
    calc
      _ = r^n*((D : ℝ)^2 * ∏ v : Place F, g v) := by rw [pp]; ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left lt.le r1pos.le
  have d1 : (1 : ℝ) ≤ D := by exact_mod_cast d0
  have dsq : (D : ℝ) ≤ (D : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.2 d1) (Nat.cast_nonneg D)]
  have pr : (1 : ℝ) ≤ ∏ v : Place F, f v := Finset.one_le_prod₀ fun v _ => f1 v
  have dBound := dsq.trans ((le_mul_of_one_le_right (by positivity) pr).trans combined)
  refine ⟨D,d0,dBound,int,?_⟩
  intro v
  have fv : f v ≤ ∏ w : Place F, f w := by
    have le := Finset.prod_le_prod_of_subset_of_one_le₀
      (Finset.singleton_subset_iff.2 (Finset.mem_univ v))
      (f := f) (fun w _ => zero_le_one.trans (f1 w)) (fun w _ _ => f1 w)
    simpa only [Finset.prod_singleton] using le
  have fv' := fv.trans ((le_mul_of_one_le_left (zero_le_one.trans pr) (one_le_pow₀ d1)).trans combined)
  have powOne : 1 ≤ r^n := one_le_pow₀ rge
  have sq : (v z-v q.t)^2 ≤ r^n := by
    unfold f g at fv'
    rw [mul_add, mul_inv_cancel₀ rp.ne'] at fv'
    have a := le_mul_of_one_le_left (sq_nonneg (v z-v q.t)) rge
    have b := le_mul_of_one_le_left (mul_nonneg rp.le (sq_nonneg (v z-v q.t))) rge
    linarith
  have diff : |v z-v q.t| ≤ r^n := by
    rw [← sq_abs] at sq
    by_contra! big
    have p1 : 0 ≤ |v z-v q.t| := abs_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.2 big.le) (sub_nonneg.2 powOne)]
  calc
    |v z| = |(v z-v q.t)+v q.t| := by rw [sub_add_cancel]
    _ ≤ |v z-v q.t| + |v q.t| := abs_add_le ..
    _ ≤ _ := add_le_add diff (tBound v)

end PrimeFiltration.OneField
