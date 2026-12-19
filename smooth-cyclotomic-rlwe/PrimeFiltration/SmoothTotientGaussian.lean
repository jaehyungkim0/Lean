import PrimeFiltration.PeriodImprovementMeanValue
import QL.Gauss.Int.Mass

namespace PrimeFiltration.OneField

open QL NumberField Module Real
open scoped ENNReal

private noncomputable def cell (t : ℝ) : Bool × ℤ := (decide (0 ≤ t), ⌊|t|⌋)

private theorem close_of_cell_eq {u v : ℝ} (h : cell u = cell v) : |u-v| < 1 := by
  have sign : 0 ≤ u ↔ 0 ≤ v := by simpa [cell] using congrArg Prod.fst h
  have floorEq : ⌊|u|⌋ = ⌊|v|⌋ := congrArg Prod.snd h
  have a := Int.floor_le |u|
  have b := Int.lt_floor_add_one |u|
  rw [floorEq] at a b
  have c := Int.floor_le |v|
  have d := Int.lt_floor_add_one |v|
  apply abs_lt.mpr
  by_cases hu : 0 ≤ u
  · simp only [abs_of_nonneg hu, abs_of_nonneg (sign.mp hu)] at a b c d
    constructor <;> linarith
  · have hv := mt sign.mpr hu
    simp only [abs_of_neg (lt_of_not_ge hu), abs_of_neg (lt_of_not_ge hv)] at a b c d
    constructor <;> linarith

private theorem cell_injective {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (u : Place F → ℝ) :
    Function.Injective (fun z : 𝓞 F => fun v : Place F => cell (u v + v (z : F))) := by
  intro z y eq
  by_contra ne
  let a := z-y
  have nz : a ≠ 0 := sub_ne_zero.mpr ne
  have one : (1 : ℝ) ≤ ∏ v : Place F, |v (a : F)| := by
    rw [← Finset.abs_prod, ← norm_eq_prod, ← Algebra.coe_norm_int]
    exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr nz)
  have lt (v : Place F) : |v (a : F)| < 1 := by
    have close := close_of_cell_eq (congrFun eq v)
    change |v ((z : F) - (y : F))| < 1
    simpa [map_sub] using close
  have small := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.univ)
    (f := fun v : Place F => |v (a : F)|) (g := fun _ => (1 : ℝ))
    (fun v _ => abs_pos.mpr ((map_ne_zero v).mpr (by exact_mod_cast nz))) (fun v _ => lt v)
    Finset.univ_nonempty
  exact (not_lt_of_ge one) (by simpa using small)

private theorem product_mass {α : Type} (w : α → ℝ≥0∞) (n : ℕ) :
    (∑' t : Fin n → α, ∏ j, w (t j)) = (∑' a, w a)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n+1) => α).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right, pow_succ']

/-- Shifted Gaussian mass for the normalized embedding lattice of the ring of integers
of any totally real number field, with no hypothesis on its integral basis. -/
theorem integerShiftedMass_le {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {s : ℝ} (hs : 1 ≤ s) (u : Place F → ℝ) :
    (∑' z : 𝓞 F, ENNReal.ofReal (exp (-π * mean fun v : Place F =>
      (u v + v (z : F))^2 / s^2))) ≤ ENNReal.ofReal ((4 * sqrt (finrank ℚ F) * s)^finrank ℚ F) := by
  classical
  let n := finrank ℚ F
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (finrank_pos : 0 < finrank ℚ F)
  let t := sqrt n * s
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hn) hs
  have sq : t^2 = (n : ℝ)*s^2 := by rw [show t = _ from rfl, mul_pow, Real.sq_sqrt (by positivity)]
  let w (a : Bool × ℤ) := ENNReal.ofReal (exp (-π * ((a.2 : ℝ)^2/t^2)))
  have line : (∑' a, w a) ≤ ENNReal.ofReal (4*t) := by
    rw [ENNReal.tsum_prod']
    have each (b : Bool) : (∑' k : ℤ, w (b,k)) ≤ ENNReal.ofReal (1+t) := by
      have summable := gaussSummable_int (zero_lt_one.trans_le ht) 0
      change (∑' k : ℤ, ENNReal.ofReal (exp (-π * ((k : ℝ)^2/t^2)))) ≤ _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le)
        (by simpa [GaussSummable] using summable)]
      apply ENNReal.ofReal_le_ofReal
      simpa [intMass, gaussianSum] using intMass_le_one_add (zero_lt_one.trans_le ht) 0
    calc
      _ ≤ ∑' _ : Bool, ENNReal.ofReal (1+t) := ENNReal.tsum_le_tsum each
      _ = ENNReal.ofReal ((1+t)+(1+t)) := by
        rw [ENNReal.ofReal_add (p := 1+t) (q := 1+t) (by linarith) (by linarith)]
        simp [tsum_fintype, two_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  let e := Fintype.equivFinOfCardEq (QL.card_place (E := F) (𝕜 := ℝ))
  let code (z : 𝓞 F) (i : Fin n) := cell (u (e.symm i) + (e.symm i) (z : F))
  have inj : Function.Injective code := by
    intro z y h
    apply cell_injective u
    funext v
    simpa [code] using congrFun h (e v)
  have point (z : 𝓞 F) : ENNReal.ofReal (exp (-π * mean fun v : Place F =>
      (u v + v (z : F))^2/s^2)) ≤ ∏ j, w (code z j) := by
    have factor (i : Fin n) :
        ((code z i).2 : ℝ)^2 ≤ (u (e.symm i) + (e.symm i) (z : F))^2 := by
      let x := u (e.symm i) + (e.symm i) (z : F)
      have lo : (0 : ℝ) ≤ ⌊|x|⌋ := by exact_mod_cast Int.floor_nonneg.mpr (abs_nonneg x)
      simpa [code, cell, x, sq_abs] using pow_le_pow_left₀ lo (Int.floor_le |x|) 2
    simp only [w, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le), ← Real.exp_sum]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr pi_pos.le)
    rw [mean, ← Finset.sum_div, ← Finset.sum_div, div_div, sq, mul_comm (s^2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (Finset.sum_le_sum fun i _ => factor i).trans_eq
      (e.symm.sum_comp (fun v : Place F => (u v + v (z : F))^2))
  calc
    _ ≤ ∑' z : 𝓞 F, ∏ j, w (code z j) := ENNReal.tsum_le_tsum point
    _ ≤ ∑' a : Fin n → Bool × ℤ, ∏ j, w (a j) :=
      ENNReal.tsum_comp_le_tsum_of_injective inj (fun a => ∏ j, w (a j))
    _ = _ := product_mass w n
    _ ≤ (ENNReal.ofReal (4*t))^n := pow_le_pow_left' line _
    _ = _ := by rw [← ENNReal.ofReal_pow (by positivity)]; simp [t,n,mul_assoc]

end PrimeFiltration.OneField
