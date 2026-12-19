import SubexponentialFiltration.IndependentQuadric
import Mathlib.Analysis.SumIntegralExpDecay

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Module NumberField Finset
open scoped Nat

theorem binaryInterior : (1 : ℕ) ∈ Set.Ioo 0 2 := by decide

theorem binaryShape_eq {m : ℕ} (α : Alpha binaryInterior m) :
    α.sh = α.size • ω 2 1 := by
  have h : α.sh.row 1 = 0 := α.row_min
  have e : α.size = α.sh.row 0 := by
    simpa [Alpha.size] using size_eq_sum_row_of_mem α.mem (r := 1) (by decide)
  refine ext_row fun i hi => ?_
  interval_cases i <;> simp [row_ω one_le_two, e, h]

theorem binaryShape_size_le {m : ℕ} (α : Alpha binaryInterior m) : α.size ≤ m := by
  have h := α.cols_le
  rw [binaryShape_eq α, cols_smul, cols_ω one_pos one_le_two, mul_one] at h
  exact h

private theorem binaryShape_size_injective (m : ℕ) :
    Function.Injective (fun α : AlphaEven binaryInterior m => α.1.size) := by
  intro a b h
  apply Subtype.ext
  apply Alpha.ext
  change a.1.size = b.1.size at h
  rw [binaryShape_eq a.1, binaryShape_eq b.1, h]

variable {E : Type} [Field E] [NumberField E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

/-- The coefficient of a binary component in the quadric error budget.
At high orders the extra rank factor is absorbed by one power of
`a/m`. This uses the pinned Weyl-module operator estimate directly. -/
theorem binaryWeight_le (U : LatData E (Fin 2)) {j : ℕ} (hj : 0 < j)
    (α : AlphaEven binaryInterior (2*j)) (ha : 2 ≤ α.1.size) :
    let C := calculus U binaryInterior j
    let a := (α.1.size : ℝ)
    (C.w α : ℝ) ≤ 192 * a^4 / (2*j) := by
  intro C a
  let m : ℝ := 2*(j : ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  have ma : a ≤ m := by dsimp [m, a]; exact_mod_cast binaryShape_size_le α.1
  have pa : (2 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast ha
  have a₀ : 0 ≤ a := by linarith
  have base : 0 < a/m := div_pos (by linarith) hm
  have one : a/m ≤ 1 := (div_le_one hm).2 ma
  have hmNat : 0 < 2*j := by omega
  have ne := isEps_epsNear (g := 1) (by decide : 2 ≤ (2 : ℕ)) hmNat α.1.sh α.1.mem
  have eps : (C.eps α : ℝ) ≤ 8*(a+1)^2*(a/m)^(a/2) := by
    have bound := ne.le_four
    change (C.eps α : ℝ) ≤ _ at bound
    have shapeSize : α.1.sh.size = α.1.size := rfl
    have tg1 : tg 2 1 = 1 := rfl
    have delta : delta0 2 = 1 := rfl
    have choose : bE 1 α.1.size = α.1.size + 1 := by simp [bE, add_comm]
    unfold epsBound at bound
    rw [tg1, delta, shapeSize, choose] at bound
    push_cast at bound
    simp only [pow_one, one_mul] at bound
    change (C.eps α : ℝ) ≤ 4*(2*(a+1)^2*min 1 ((a/m)^(a/2))) at bound
    rw [min_eq_right (Real.rpow_le_one base.le one (by positivity))] at bound
    exact bound.trans_eq (by ring)
  have eps1 : (C.eps α : ℝ) ≤ 8*(a+1)^2*(a/m) := by
    refine eps.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge base one
      (show (1 : ℝ) ≤ a/2 by linarith)
  have sqBound : (a+1)^2 ≤ 4*a^2 := by
    have hh : a+1 ≤ 2*a := by linarith
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ a+1) hh 2]
  by_cases low : α.1.size < 12
  · have hw : C.w α = C.eps α := ite_eq_left low
    rw [hw]
    refine eps1.trans ?_
    rw [← mul_div_assoc]
    change _ ≤ 192*a^4/m
    apply div_le_div_of_nonneg_right _ hm.le
    have h := mul_le_mul_of_nonneg_right sqBound a₀
    have h' := mul_le_mul_of_nonneg_right (show 1 ≤ a by linarith) (pow_nonneg a₀ 3)
    nlinarith only [h, h', pow_nonneg a₀ 4]
  · have high : (4 : ℝ) ≤ a := by
      have h : (12 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast Nat.le_of_not_gt low
      linarith
    have hw : C.w α = (3 * (j : ℚ)) * C.eps α := by
      unfold Calculus.w
      change (if α.1.size < 12 then C.eps α else (3 * (j : ℚ))^1 * C.eps α) = _
      rw [ite_eq_right low, pow_one]
    have eps2 : (C.eps α : ℝ) ≤ 8*(a+1)^2*(a/m)^2 := by
      refine eps.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge base one
        (show (2 : ℝ) ≤ a/2 by linarith)
    have h3 : (3*(j : ℝ)) ≤ 2*m := by dsimp [m]; linarith only [Nat.cast_nonneg (α := ℝ) j]
    rw [hw, Rat.cast_mul, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    refine (mul_le_mul_of_nonneg_left eps2 (by positivity)).trans
      ((mul_le_mul_of_nonneg_right h3 (by positivity)).trans ?_)
    have eq : 2*m*(8*(a+1)^2*(a/m)^2) = 16*(a+1)^2*a^2/m := by
      field_simp
      norm_num
    rw [eq]
    change _ ≤ 192*a^4/m
    apply div_le_div_of_nonneg_right _ hm.le
    have h := mul_le_mul_of_nonneg_right sqBound (sq_nonneg a)
    nlinarith only [h, pow_nonneg a₀ 4]

/-- A bound uniform in the tensor degree. Summing an exponentially
damped fourth moment keeps the whole weighted error proportional to
the inverse tensor degree. The high-order rank loss is included. -/
theorem binaryWeightedComponentSum (U : LatData E (Fin 2)) [IsTotallyReal E] {j : ℕ} (hj : 2 ≤ j)
    (scale : AlphaEven binaryInterior (2*j) → ℚ) {H s : ℝ}
    (hH : 0 ≤ H) (hs : 1 ≤ s)
    (hscale : ∀ α, α ≠ ⊥ → Real.sqrt (scale α) ≤
      H * Real.exp (-(((α.1.size : ℝ)-2)/s))) :
    let C := calculus U binaryInterior j
    (∑ α ∈ univ.filter (fun α => α ≠ ⊥), (C.w α : ℝ) * Real.sqrt (scale α)) ≤
      (4608 * Real.exp 3 * s^5) * H / (2*j) := by
  classical
  intro C
  let m : ℝ := 2*(j : ℝ)
  have hm : 0 < m := by dsimp [m]; positivity
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let W : Finset (AlphaEven binaryInterior (2*j)) := univ.filter (· ≠ ⊥)
  let v (a : ℕ) := (a : ℝ)^4 * Real.exp (-(s⁻¹ * (a : ℝ)))
  let f : AlphaEven binaryInterior (2*j) → ℕ := fun a => a.1.size
  let r := 192 * H * Real.exp (2/s) / m
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have valid := valid_calculus U binaryInterior j hj
  have bound (α : AlphaEven binaryInterior (2*j)) (hα : α ∈ W) :
      (C.w α : ℝ) * Real.sqrt (scale α) ≤ r * v (f α) := by
    have hne : α ≠ ⊥ := (mem_filter.mp hα).2
    have h2 : 2 ≤ α.1.size := Nat.le_of_not_gt (fun small => hne ((valid.size_lt_two α).1 small))
    have hw : 0 ≤ (C.w α : ℝ) := by
      have ep := valid.eps_pos α
      unfold Calculus.w
      split_ifs <;> positivity
    have w := binaryWeight_le U (by omega : 0 < j) α h2
    dsimp only at w
    refine (mul_le_mul_of_nonneg_left (hscale α hne) hw).trans
      ((mul_le_mul_of_nonneg_right w (by positivity)).trans_eq ?_)
    dsimp [r, v, f, m]
    rw [show -(((α.1.size : ℝ)-2)/s) = 2/s + -(s⁻¹*(α.1.size : ℝ)) by ring, Real.exp_add]
    ring
  have image : W.image f ⊆ Iic (2*j) := by
    intro a ha
    obtain ⟨α, _, rfl⟩ := mem_image.1 ha
    exact mem_Iic.2 (binaryShape_size_le α.1)
  have expBound : Real.exp (2/s) * Real.exp (s⁻¹) ≤ Real.exp 3 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [← one_div, ← add_div]
    apply (div_le_iff₀ hs₀).2
    linarith
  calc
    _ ≤ ∑ a ∈ W, r*v (f a) := sum_le_sum bound
    _ = r * ∑ a ∈ W.image f, v a := by
      rw [sum_image (binaryShape_size_injective _).injOn, mul_sum]
    _ ≤ r * ∑ a ∈ Iic (2*j), v a :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg image (fun a _ _ => by
        dsimp [v]; positivity)) hr
    _ ≤ r * (Real.exp (s⁻¹) * ((4 ! : ℕ) : ℝ) / (s⁻¹)^5) :=
      mul_le_mul_of_nonneg_left (sum_Iic_pow_mul_exp_neg_le (k := 4) (inv_pos.mpr hs₀)) hr
    _ = (4608 * (Real.exp (2/s) * Real.exp (s⁻¹)) * s^5) * H / m := by
      dsimp [r]
      rw [inv_pow, div_inv_eq_mul]
      norm_num [Nat.factorial]
      ring
    _ ≤ _ := by
      change _ ≤ (4608 * Real.exp 3 * s^5) * H / m
      gcongr

end SubexponentialFiltration
