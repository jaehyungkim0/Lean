import PrimeFiltration.PrimePowerSketchAccept
import PrimeFiltration.PrimePowerImprovementTail
import PrimeFiltration.PeriodRankOneWrittenTrial

namespace PrimeFiltration

open QL Module NumberField Matrix OneField RankOne
open scoped MatrixOrder

section
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

private theorem scalar_form_le (x y : ℝ) :
    formMatrix x ≤ formMatrix y ↔ x ≤ y := by
  rw [Matrix.le_iff]
  have diag : formMatrix y - formMatrix x =
      Matrix.diagonal (fun _ => y-x) := by
    ext i j
    have eq : i = j := Subsingleton.elim _ _
    subst j
    simp [formMatrix]
  rw [diag, Matrix.posSemidef_diagonal_iff]
  exact ⟨fun h => sub_nonneg.1 (h 0), fun h _ => sub_nonneg.2 h⟩

theorem primePowerRootAccept_iff (hT : IsMultiplicationTable θ T)
    (h x : Fin n → ℚ) (ρ : ℚ) :
    periodRootAccept T h x ρ ↔ ∀ v : Place F,
      |v (θ.equivFun.symm x) - 4*(ρ : ℝ)*v (θ.equivFun.symm h)| ≤ (ρ : ℝ)*v (θ.equivFun.symm h) := by
  let B : Matrix (Fin 1) (Fin 1) (Fin n → ℚ) := fun _ _ => x - (4*ρ : ℚ) • h
  let C : Matrix (Fin 1) (Fin 1) (Fin n → ℚ) := fun _ _ => ρ • h
  change periodAbsLe T B C ↔ _
  have test : periodAbsLe T B C ↔ AbsLe (B.map θ.equivFun.symm) (C.map θ.equivFun.symm) :=
    primePowerAbsLe_of_table hT B C
  rw [test]
  let H := θ.equivFun.symm h
  let X := θ.equivFun.symm x
  have left (v : Place F) : v (θ.equivFun.symm (x - (4*ρ : ℚ) • h)) = v X - 4*(ρ : ℝ)*v H := by
    simp only [map_sub, map_smul, Rat.smul_def, map_mul, map_ratCast, Rat.cast_mul, Rat.cast_ofNat, map_ofNat]
    rfl
  have right (v : Place F) : v (θ.equivFun.symm (ρ • h)) = (ρ : ℝ)*v H := by
    simp only [map_smul, Rat.smul_def, map_mul, map_ratCast]
    rfl
  unfold AbsLe TotLe
  rw [← forall_and]
  apply forall_congr'
  intro v
  have first : (B.map θ.equivFun.symm).map v = formMatrix (v X - 4*(ρ : ℝ)*v H) :=
    Matrix.ext fun _ _ => left v
  have second : (-(B.map θ.equivFun.symm)).map v = formMatrix (-(v X - 4*(ρ : ℝ)*v H)) := by
    apply Matrix.ext
    intro i j
    change v (-θ.equivFun.symm (x - (4*ρ : ℚ) • h)) = _
    rw [map_neg, left]
    rfl
  have neutral : (C.map θ.equivFun.symm).map v = formMatrix ((ρ : ℝ)*v H) :=
    Matrix.ext fun _ _ => right v
  rw [first, second, neutral, scalar_form_le, scalar_form_le, abs_le]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨neg_le.mp h₂, h₁⟩, fun ⟨h₁,h₂⟩ => ⟨h₂, neg_le.mpr h₁⟩⟩

end

section
variable {p : ℕ} {F : Type} [Field F]

private theorem scalar_place_error (v : Place F) (u c : Fin 1 → F) :
    ‖complexValue (atPlace v (u-c)) (fun _ => 1)‖ = |v (u 0)-v (c 0)| := by
  simp [complexValue_apply, atPlace, dotProduct, Pi.sub_apply, map_sub,
    ← Complex.ofReal_sub]

private theorem scalar_hermitian (x : F) (v : Place F) :
    hermitianProduct ((formMatrix x).map v) (fun _ => 1) = v x := by
  simp [hermitianProduct_apply, sesq_apply, dotProduct, mulVec, formMatrix]

private theorem degree_log_le {m : ℕ} (hm : 0 < m) :
    1 ≤ Real.log (20 * (m : ℝ)) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    1 ≤ Real.log 20 := by interval
    _ ≤ Real.log (20 * (m : ℝ)) := Real.log_le_log (by norm_num) (by linarith)

private theorem scalar_width (n : ℕ) (s : ℚ) (H : F) (k : ℕ) :
    let a : ℚ := 64 * (p : ℚ)^2 * n * s
    ∀ v : Place F, v ((a : F) * H^(2*k)) =
      64 * (p : ℝ)^2 * (n : ℝ) * (s : ℝ) * ((v H)^k)^2 := by
  intro a v
  simp only [map_mul, map_ratCast, map_pow, a, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_natCast, two_mul, pow_add]
  ring

private theorem scalar_posDef (S : F) (h : ∀ v : Place F, 0 < v S) :
    TotPos (formMatrix S) :=
  fun v => posDef_unique.2 (h v)

variable [NumberField F] [IsTotallyReal F]

theorem primePowerScalarWidth_spec (hp : 0 < p) (H Y : F) (k : ℕ) (s : ℚ) (hs : 0 < s)
    (hH : ∀ v : Place F, 0 < v H)
    (major : ∀ v : Place F, v Y ≤ (s : ℝ) * (v H)^(2*k)) :
    let n := finrank ℚ F
    let S := ((periodScalarWidth p n s : ℚ) : F) * H^(2*k)
    TotPos (formMatrix S) ∧
      (∑ v : Place F, (((formMatrix S).map v)⁻¹ * (formMatrix Y).map v).trace) ≤ 1/(2^6*(p : ℝ)^2) := by
  let n := finrank ℚ F
  let S := ((periodScalarWidth p n s : ℚ) : F) * H^(2*k)
  have npos : (0 : ℝ) < n := by exact_mod_cast (finrank_pos (R := ℚ) (M := F))
  have ppos : (0 : ℝ) < p := by exact_mod_cast hp
  have spos : 0 < (s : ℝ) := Rat.cast_pos.2 hs
  have width (v : Place F) : v S = 64 * (p : ℝ)^2 * (n : ℝ) * (s : ℝ) * ((v H)^k)^2 :=
    scalar_width (p := p) n s H k v
  have vp (v : Place F) : 0 < v S := by rw [width]; positivity [hH v]
  have trace (v : Place F) :
      (((formMatrix S).map v)⁻¹ * (formMatrix Y).map v).trace = v Y / v S := by
    have inv : ((formMatrix S).map v)⁻¹ = formMatrix ((v S)⁻¹) := by
      apply Matrix.inv_eq_left_inv
      ext i j
      have h : i = j := Subsingleton.elim _ _
      subst j
      simp [Matrix.mul_apply, formMatrix, (vp v).ne']
    rw [inv]
    simp [Matrix.trace, Matrix.mul_apply, formMatrix, div_eq_mul_inv, mul_comm]
  refine ⟨scalar_posDef S vp, ?_⟩
  have localBound (v : Place F) :
      (((formMatrix S).map v)⁻¹ * (formMatrix Y).map v).trace ≤ 1/(64*(p : ℝ)^2*n) := by
    rw [trace, div_le_div_iff₀ (vp v) (by positivity), one_mul, width]
    have eq : v H ^ (2*k) = (v H ^ k)^2 := by rw [mul_comm 2 k, pow_mul]
    have majorV := major v
    rw [eq] at majorV
    calc
      _ ≤ (s : ℝ) * (v H ^ k)^2 * (64*(p : ℝ)^2*n) :=
        mul_le_mul_of_nonneg_right majorV (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ _ : Place F, 1/(64*(p : ℝ)^2*n) := Finset.sum_le_sum fun v _ => localBound v
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_place]
      change (n : ℝ) * (1/(64*(p : ℝ)^2*n)) = 1/(2^6*(p : ℝ)^2)
      norm_num
      field_simp

end

variable {p a t : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(a+1)} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]

set_option maxHeartbeats 800000 in
/-- One scalar sample passes the all-place error bound with probability
at least three quarters. The variance cap is expressed in the unpowered
line metric at each real place. -/
theorem primePowerScalarGaussian_reject_quarter (hz : IsPrimitiveRoot ζ (p^(a+1))) (odd : p ≠ 2)
    (ht : 0 < t) (clears : ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F))) {D : ℕ}
    {M : HermitianLattice F (Fin 1)} [M.Full] {φ : Matrix (Fin 1) (Fin 1) F}
    {S : F} (integral : M.HasIntegralValues φ) (pos : TotPos φ)
    (width : TotPos (formMatrix S))
    (trace : ∑ v : Place F, (((formMatrix S).map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*((t*p^2 : ℕ) : ℝ)))
    {e : Fin D → Fin 1 → F} (he : IsZBasis (sharpMod M.carrierModule) e)
    (c : Fin 1 → F) (eighth : Bool) (H : F) (k : ℕ) (ρ : ℚ) (hρ : 0 ≤ ρ)
    (hH : ∀ v : Place F, 0 < v H)
    (cap : ∀ v : Place F, Real.log (20 * (finrank ℚ F : ℝ)) * finrank ℚ F * v S ≤
      ((ρ : ℝ) * (v H)^k)^2) :
    (primePowerInstOn (t*p^2) e φ (formMatrix S) c eighth).law.prob
      {y | ¬ ∀ v : Place F, |v (ofCoordsOn e y 0) - v (c 0)| ≤ (ρ : ℝ) * (v H)^k} ≤ 1/4 := by
  let x := Real.log (20 * (finrank ℚ F : ℝ))
  have x1 : 1 ≤ x := degree_log_le finrank_pos
  let μ := (primePowerInstOn (t*p^2) e φ (formMatrix S) c eighth).law
  let event (v : Place F) : Set (Fin D → ℤ) :=
    {y | ¬ ‖complexValue (atPlace v (ofCoordsOn e y - c)) (fun _ => 1)‖^2 ≤
      x * finrank ℚ F * hermitianProduct ((formMatrix S).map v) (fun _ => 1)}
  have tail (v : Place F) : μ.prob (event v) ≤ 5 * Real.exp (-x) :=
    primePowerInstOn_tail hz odd ht clears integral pos width trace he c eighth v (fun _ => 1) x1
  refine (PMF.pr_le_sum_of_subset μ ?_).trans
    ((Finset.sum_le_sum fun v _ => tail v).trans ?_)
  · intro y hy
    by_contra! all
    apply hy
    intro v
    have inequality : ‖complexValue (atPlace v (ofCoordsOn e y - c)) (fun _ => 1)‖^2 ≤
        x * finrank ℚ F * hermitianProduct ((formMatrix S).map v) (fun _ => 1) :=
      not_not.mp (all v)
    rw [scalar_place_error, scalar_hermitian] at inequality
    exact le_of_sq_le_sq (inequality.trans (cap v)) (by positivity [hH v])
  · have npos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast (finrank_pos (R := ℚ) (M := F))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_place]
    dsimp only [x]
    rw [Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
    norm_num

end PrimeFiltration
