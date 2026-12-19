import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SubexponentialFiltration

/-- The arithmetic balance in the ascent, before fixed polynomial losses.
The terms measure the shearing error and the exceptional direction. -/
theorem ascent_balance {A m S w lambda I₂ P : ℝ}
    (hA : 1 ≤ A) (hm : 1 ≤ m) (hS : 0 ≤ S) (hP : 0 ≤ P)
    (hI : I₂ ≤ P * A ^ 2 * S)
    (hlambda : lambda ≤ P * S / m)
    (hw₁ : A * Real.sqrt m ≤ w) (hw₂ : w ≤ 2 * A * Real.sqrt m) :
    lambda + A * (w * lambda + I₂ / w) ≤ 4 * P * A ^ 2 * S / Real.sqrt m := by
  have hsq := Real.sq_sqrt (show 0 ≤ m by linarith)
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 (by linarith)
  have hs1 : 1 ≤ Real.sqrt m := by nlinarith
  have hA0 : 0 < A := by linarith
  have hw : 0 < w := (mul_pos hA0 hs).trans_le hw₁
  have hPS : 0 ≤ P * S := mul_nonneg hP hS
  have hmain : 0 ≤ P * A ^ 2 * S := by positivity
  have h1 : lambda ≤ P * A ^ 2 * S / Real.sqrt m := calc
    lambda ≤ P * S / m := hlambda
    _ ≤ P * S / Real.sqrt m := by
      apply div_le_div_of_nonneg_left hPS hs
      nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (Real.sqrt_nonneg m)]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hs.le
      nlinarith [mul_nonneg hPS (show 0 ≤ A ^ 2 - 1 by nlinarith)]
  have h2 : A * (w * lambda) ≤ 2 * (P * A ^ 2 * S / Real.sqrt m) := calc
    _ ≤ A * (w * (P * S / m)) := by gcongr
    _ ≤ A * ((2 * A * Real.sqrt m) * (P * S / m)) := by gcongr
    _ = _ := by
      field_simp
      rw [hsq]
      ring
  have h3 : A * (I₂ / w) ≤ P * A ^ 2 * S / Real.sqrt m := calc
    _ ≤ A * ((P * A ^ 2 * S) / w) := by gcongr
    _ ≤ A * ((P * A ^ 2 * S) / (A * Real.sqrt m)) := by
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hmain (mul_pos hA0 hs) hw₁) hA0.le
    _ = _ := by field_simp
  rw [mul_add]
  calc
    _ ≤ P * A ^ 2 * S / Real.sqrt m +
        (2 * (P * A ^ 2 * S / Real.sqrt m) + P * A ^ 2 * S / Real.sqrt m) :=
      add_le_add h1 (add_le_add h2 h3)
    _ = _ := by ring

/-- Squaring each even-degree scale bound accumulates a factorial gain.
The index `j` represents tensor degree `2*j`. A fixed dyadic rounding
loss can be included in `C`. -/
theorem ascent_factorial (S : ℕ → ℝ) {C : ℝ}
    (hS : ∀ j, 0 ≤ S j)
    (hstep : ∀ j, S (j + 1) ≤ C * S j / Real.sqrt (2 * ((j : ℝ) + 1)))
    (j : ℕ) :
    (S j) ^ 2 * ((2 : ℝ) ^ j * (j.factorial : ℝ)) ≤ (C ^ 2) ^ j * (S 0) ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : 0 < 2 * ((j : ℝ) + 1) := by positivity
    have hroot : 0 < Real.sqrt (2 * ((j : ℝ) + 1)) := Real.sqrt_pos.2 hp
    have hmul := (le_div_iff₀ hroot).mp (hstep j)
    have hleft : 0 ≤ S (j + 1) * Real.sqrt (2 * ((j : ℝ) + 1)) :=
      mul_nonneg (hS _) hroot.le
    have hright := hleft.trans hmul
    have hsq := mul_le_mul hmul hmul hleft hright
    have hlocal : (S (j + 1)) ^ 2 * (2 * ((j : ℝ) + 1)) ≤ C ^ 2 * (S j) ^ 2 := by
      simpa only [← pow_two, mul_pow, Real.sq_sqrt hp.le] using hsq
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (2 : ℝ), pow_succ (C ^ 2)]
    calc
      _ = (S (j + 1)) ^ 2 * (2 * ((j : ℝ) + 1)) * ((2 : ℝ) ^ j * (j.factorial : ℝ)) := by ring
      _ ≤ C ^ 2 * (S j) ^ 2 * ((2 : ℝ) ^ j * (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hlocal (by positivity)
      _ = C ^ 2 * ((S j) ^ 2 * ((2 : ℝ) ^ j * (j.factorial : ℝ))) := by ring
      _ ≤ C ^ 2 * ((C ^ 2) ^ j * (S 0) ^ 2) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by ring

/-- An integer-only block choice. The cap handles the small dimensions. -/
def chooseBlock (n : ℕ) : ℕ := min n (Nat.sqrt (n * Nat.clog 2 (2 * n)) + 1)

/-- The computable block rank realizes the time exponent, including the
additive quasi-polynomial overhead. -/
theorem block_parameter {n : ℕ} (hn : 2 ≤ n) :
    let L := Real.log (2 * (n : ℝ))
    let t := Real.sqrt ((n : ℝ) * L)
    let k := chooseBlock n
    2 ≤ k ∧ k ≤ n ∧
      (k : ℝ) + ((n : ℝ) / k) * Real.log (2 * (k : ℝ)) + L ^ 2 ≤ 8 * t := by
  let L := Real.log (2 * (n : ℝ))
  let t := Real.sqrt ((n : ℝ) * L)
  let k := chooseBlock n
  change 2 ≤ k ∧ k ≤ n ∧
    (k : ℝ) + ((n : ℝ) / k) * Real.log (2 * (k : ℝ)) + L ^ 2 ≤ 8 * t
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL₁ : 1 < L := by
    have h := Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by linarith : (2.7182818286 : ℝ) < 2 * n))
    simpa [L] using h
  have hL₀ : 0 ≤ L := by linarith
  have hLn : L ≤ n := by
    dsimp [L]
    rw [Real.log_mul (by norm_num) hn0.ne']
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hn0]
  have ht₀ : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = n * L := Real.sq_sqrt (mul_nonneg hn0.le hL₀)
  have ht₁ : 1 < t := by
    by_contra! h
    have hh := mul_le_mul h h ht₀ (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hL₁.le)]
  have htn : t ≤ n := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left hLn hn0.le, mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hn0 ht₀)]
  let c := Nat.clog 2 (2 * n)
  let u := Nat.sqrt (n * c)
  have hc : c = ⌈Real.logb 2 (2 * (n : ℝ))⌉₊ := by
    simpa only [c, Nat.cast_mul, Nat.cast_ofNat] using (Real.natCeil_logb_natCast 2 (2 * n)).symm
  have hlog2lo : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hlogb₀ : 0 ≤ Real.logb 2 (2 * (n : ℝ)) := div_nonneg hL₀ hlog2pos.le
  have hclo : L ≤ c := by
    calc
      L ≤ Real.logb 2 (2 * (n : ℝ)) :=
        (le_div_iff₀ hlog2pos).2 (by nlinarith [mul_le_mul_of_nonneg_left hlog2hi hL₀])
      _ ≤ c := hc ▸ Nat.le_ceil _
  have hchi : (c : ℝ) ≤ 3 * L := by
    have hh : Real.logb 2 (2 * (n : ℝ)) ≤ 2 * L :=
      (div_le_iff₀ hlog2pos).2 (by nlinarith [mul_le_mul_of_nonneg_right hlog2lo hL₀])
    rw [hc]
    linarith [Nat.ceil_lt_add_one hlogb₀]
  have hul : (n : ℝ) * c < ((u : ℝ) + 1) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' (n * c)
  have huh : (u : ℝ) ^ 2 ≤ (n : ℝ) * c := by
    exact_mod_cast Nat.sqrt_le' (n * c)
  have hu₀ : (0 : ℝ) ≤ u := by positivity
  have htu : t ≤ (u : ℝ) + 1 := by
    by_contra! h
    nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr hclo),
      mul_pos (sub_pos.mpr h) (show 0 < t + ((u : ℝ) + 1) by linarith)]
  have hu_le : (u : ℝ) ≤ 2 * t := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left hchi hn0.le, sq_nonneg t,
      mul_pos (sub_pos.mpr h) (show 0 < (u : ℝ) + 2 * t by linarith)]
  have htk : t ≤ (k : ℝ) := by
    change t ≤ ((min n (u + 1) : ℕ) : ℝ)
    simpa only [Nat.cast_min, Nat.cast_add, Nat.cast_one, le_min_iff] using And.intro htn htu
  have hk₂ : 2 ≤ k := by
    by_contra! h
    have hk₁ : k ≤ 1 := by omega
    have hk₁' : (k : ℝ) ≤ 1 := by exact_mod_cast hk₁
    linarith
  have hkn : k ≤ n := min_le_left ..
  have hk₀ : (0 : ℝ) < k := lt_of_lt_of_le (by linarith : (0 : ℝ) < t) htk
  have hk_le : (k : ℝ) ≤ 3 * t := by
    have hku : k ≤ u + 1 := min_le_right ..
    have hku' : (k : ℝ) ≤ (u : ℝ) + 1 := by exact_mod_cast hku
    linarith
  have hlog : Real.log (2 * (k : ℝ)) ≤ L := by
    apply Real.log_le_log (by positivity)
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have hfrac : ((n : ℝ) / k) * Real.log (2 * (k : ℝ)) ≤ t := calc
    _ ≤ ((n : ℝ) / k) * L :=
      mul_le_mul_of_nonneg_left hlog (div_nonneg hn0.le hk₀.le)
    _ = ((n : ℝ) * L) / k := by ring
    _ ≤ _ := (div_le_iff₀ hk₀).mpr (by nlinarith [mul_le_mul_of_nonneg_left htk ht₀])
  have hcubic : L ^ 3 ≤ 12 * n := by
    have h := Real.pow_div_factorial_le_exp L hL₀ 3
    rw [show Real.exp L = 2 * (n : ℝ) by exact Real.exp_log (by positivity)] at h
    norm_num [Nat.factorial] at h
    linarith
  have hsquare : L ^ 2 ≤ 4 * t := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_right hcubic hL₀
    have hpos := mul_pos (sub_pos.mpr h) (show 0 < L ^ 2 + 4 * t by positivity)
    nlinarith [sq_nonneg t]
  exact ⟨hk₂, hkn, by linarith⟩

end SubexponentialFiltration
