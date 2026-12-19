import QL.Gauss.Int.Mass
import QL.Text.Alg.Semantics.Prob
import Mathlib.Analysis.Complex.ExponentialBounds

namespace PrimeFiltration.OneField

open QL Real
open scoped ENNReal

private theorem periodIntMass_le {s : ℝ} (hs : 1 ≤ s) {m : ℝ} (hm : 1/2 ≤ m) (t : ℝ) :
    ∑' z : ℤ, ENNReal.ofReal (Real.exp (-Real.pi * (m*((z : ℝ)-t)^2/s^2))) ≤
      ENNReal.ofReal (2*s) := by
  let u := sqrt 2 * s
  have sPos : 0 < s := zero_lt_one.trans_le hs
  have uOne : 1 ≤ u := by
    dsimp [u]
    exact one_le_mul_of_one_le_of_one_le ((le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)) hs
  have uPos := zero_lt_one.trans_le uOne
  have sqU : u^2 = 2*s^2 := by dsimp [u]; rw [mul_pow, sq_sqrt (by norm_num)]
  have small : 3*Real.exp (-Real.pi*u^2) ≤ (1/3 : ℝ) := by
    have mono : -Real.pi*u^2 ≤ -3 := by
      have bound : (3 : ℝ) ≤ Real.pi*u^2 :=
        (Real.pi_gt_three.le).trans (le_mul_of_one_le_right Real.pi_pos.le (one_le_pow₀ uOne))
      linarith
    have exp : Real.exp (-(3 : ℝ)) ≤ 1/9 := by interval
    linarith [Real.exp_le_exp.mpr mono |>.trans exp]
  have bound : intMass u t ≤ (4/3 : ℝ)*u := by
    simpa only [show (1 + 1/3 : ℝ) = 4/3 by norm_num] using
      (intMass_mem_of_le uOne small t).2
  have cmp (z : ℤ) : ((z : ℝ)-t)^2/u^2 ≤ m*((z : ℝ)-t)^2/s^2 := by
    rw [sqU, show ((z : ℝ)-t)^2/(2*s^2) = (1/2)*((z : ℝ)-t)^2/s^2 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (sq_nonneg _)
  refine (ENNReal.tsum_le_tsum (g := fun z : ℤ => ENNReal.ofReal (Real.exp (-Real.pi *
    (((z : ℝ)-t)^2/u^2)))) fun z => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (cmp z) (neg_nonpos.2 Real.pi_pos.le)))).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => (Real.exp_pos _).le) (gaussSummable_int uPos t)]
  change ENNReal.ofReal (intMass u t) ≤ _
  apply ENNReal.ofReal_le_ofReal
  refine bound.trans ?_
  have sqrtB : sqrt (2 : ℝ) ≤ 3/2 := (sqrt_le_left (by norm_num)).2 (by norm_num)
  dsimp [u]
  nlinarith only [mul_le_mul_of_nonneg_right sqrtB sPos.le]

noncomputable def periodArrowSquare {n : ℕ} (a c : ℝ) (x : Fin n → ℝ) : ℝ :=
  a * ((∑ i, x i ^ 2) - (∑ i, x i)^2/(n+c))

private theorem periodArrowSquare_step {n : ℕ} (a c u : ℝ) (hc : 0 < c) (x : Fin n → ℝ) :
    periodArrowSquare a c (Fin.cons u x) =
      (a*(n+c)/(n+1+c))*(u-(∑ i, x i)/(n+c))^2 + periodArrowSquare a c x := by
  unfold periodArrowSquare
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_succ]
  have nz : (n : ℝ)+c ≠ 0 := (by positivity : (0 : ℝ) < n+c).ne'
  have nz1 : (n : ℝ)+1+c ≠ 0 := (by positivity : (0 : ℝ) < n+1+c).ne'
  field_simp
  ring

set_option maxHeartbeats 1500000 in
/-- Gaussian mass of a shifted integer lattice with the normalized
period Gram form. The estimate sums out coordinates starting with the first. -/
theorem periodArrowShiftedMass {a c s : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 1 ≤ s)
    (pivot : 1/2 ≤ a*c/(1+c)) (n : ℕ) (t : Fin n → ℝ) :
    (∑' z : Fin n → ℤ, ENNReal.ofReal (Real.exp (-Real.pi *
      (periodArrowSquare a c (fun i => t i + z i)/s^2)))) ≤ ENNReal.ofReal ((2*s)^n) := by
  induction n with
  | zero =>
    simp [periodArrowSquare]
  | succ n ih =>
    let x (y : Fin n → ℤ) := fun i => t i.succ + y i
    let m : ℝ := a*(n+c)/(n+1+c)
    have pivotN : 1/2 ≤ m := by
      apply pivot.trans
      dsimp [m]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_nonneg ha.le (Nat.cast_nonneg n)]
    have split (y : Fin n → ℤ) (z : ℤ) :
        periodArrowSquare a c (fun i => t i + ((Fin.cons (α := fun _ => ℤ) z y) i : ℝ)) =
          m * (((z : ℝ) - ((∑ i, x y i)/(n+c) - t 0))^2) + periodArrowSquare a c (x y) := by
      have eq : (fun i => t i + ((Fin.cons (α := fun _ => ℤ) z y) i : ℝ)) =
          Fin.cons (α := fun _ => ℝ) (t 0 + (z : ℝ)) (x y) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [x]
      rw [eq, periodArrowSquare_step _ _ _ hc]
      congr 3
      ring
    let f (y : Fin n → ℤ) := ENNReal.ofReal (Real.exp (-Real.pi * (periodArrowSquare a c (x y)/s^2)))
    have term (y : Fin n → ℤ) (z : ℤ) :
        ENNReal.ofReal (Real.exp (-Real.pi *
          (periodArrowSquare a c (fun i => t i + ((Fin.cons (α := fun _ => ℤ) z y) i : ℝ))/s^2))) =
          f y * ENNReal.ofReal (Real.exp (-Real.pi * (m*((z : ℝ) -
            ((∑ i, x y i)/(n+c)-t 0))^2/s^2))) := by
      rw [split, add_div, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    let e : ((Fin n → ℤ) × ℤ) ≃ (Fin (n+1) → ℤ) :=
      (Equiv.prodComm _ _).trans (Fin.consEquiv fun _ => ℤ)
    calc
      _ = ∑' y : Fin n → ℤ, ∑' z : ℤ, f y *
          ENNReal.ofReal (Real.exp (-Real.pi * (m*((z : ℝ)-((∑ i, x y i)/(n+c)-t 0))^2/s^2))) := by
        rw [← e.tsum_eq, ENNReal.tsum_prod']
        exact tsum_congr fun y => tsum_congr fun z => term y z
      _ ≤ ∑' y : Fin n → ℤ, f y * ENNReal.ofReal (2*s) := by
        refine ENNReal.tsum_le_tsum fun y => ?_
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact periodIntMass_le hs pivotN _
      _ ≤ ENNReal.ofReal ((2*s)^n) * ENNReal.ofReal (2*s) := by
        rw [ENNReal.tsum_mul_right]
        gcongr
        exact ih fun i => t i.succ
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), pow_succ]

end PrimeFiltration.OneField
