import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace SubexponentialFiltration

open Filter
open scoped Topology

/-- An absolute tensor exponent can absorb any fixed polynomial loss whose
degree parameter appears only logarithmically in the ascent. The expression
inside the power bounds the manuscript's `p` when the maximum tensor degree
is `(2 ^ (Nat.clog 2 (2*n))) ^ (4*d)`. -/
theorem uniform_tensor_exponent (C : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, 2 ≤ n →
      let p : ℝ := 2 * n * (4 * (d : ℝ) * (Nat.clog 2 (2 * n) : ℝ) + 2)
      4 * n * p ^ C ≤ (2 * (n : ℝ)) ^ d := by
  let a : ℕ := 2 * C + 2
  let K : ℝ := 18 * ((a : ℝ) + 2)
  have hK : 0 < K := by dsimp [K]; positivity
  have hKpow : 0 < K ^ C := pow_pos hK C
  have ht := tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 4)
  have hev := ht.eventually (gt_mem_nhds (show 0 < (K ^ C)⁻¹ by positivity))
  obtain ⟨s, hs⟩ := eventually_atTop.1 hev
  let e := max s 1
  let d := e + a
  have he : (1 : ℝ) ≤ e := by exact_mod_cast (le_max_right s 1)
  have hsmall := hs e (le_max_left s 1)
  have hsmall' : ((e : ℝ) ^ C) < (K ^ C)⁻¹ * (4 : ℝ) ^ e :=
    (div_lt_iff₀ (by positivity)).mp hsmall
  have hdom : (K * e) ^ C ≤ (4 : ℝ) ^ e := by
    rw [mul_pow]
    have hh := mul_lt_mul_of_pos_left hsmall' hKpow
    rw [← mul_assoc, mul_inv_cancel₀ hKpow.ne', one_mul] at hh
    exact hh.le
  refine ⟨d, by dsimp [d, e]; omega, ?_⟩
  intro n hn
  dsimp
  let N : ℝ := n
  let p : ℝ := 2 * N * (4 * (d : ℝ) * (Nat.clog 2 (2 * n) : ℝ) + 2)
  change 4 * N * p ^ C ≤ (2 * N) ^ d
  have hN : 2 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hN₀ : 0 ≤ N := by linarith
  have hd₀ : 0 ≤ (d : ℝ) := by positivity
  have hclog : Nat.clog 2 (2 * n) ≤ 2 * n :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ))).2 (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  have hclog' : (Nat.clog 2 (2 * n) : ℝ) ≤ 2 * N := by
    dsimp [N]
    exact_mod_cast hclog
  have hlinear : 18 * ((d : ℝ) + 1) ≤ K * e := by
    simp only [d, K, Nat.cast_add]
    nlinarith [mul_nonneg (show 0 ≤ (a : ℝ) + 1 by positivity) (sub_nonneg.mpr he),
      mul_nonneg (show 0 ≤ (a : ℝ) by positivity) (sub_nonneg.mpr he)]
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  have hp : p ≤ (K * e) * (2 * N) ^ 2 := calc
    p ≤ 2 * N * (4 * (d : ℝ) * (2 * N) + 2) := by
      dsimp [p]
      gcongr
    _ ≤ (18 * ((d : ℝ) + 1)) * (2 * N) ^ 2 := by
      have hh : 4 * (d : ℝ) * (2 * N) + 2 ≤ 18 * ((d : ℝ) + 1) * (2 * N) := by
        nlinarith [mul_nonneg hd₀ hN₀]
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * N by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right hlinear (sq_nonneg _)
  have hbase : (4 : ℝ) ^ e ≤ (2 * N) ^ e := by
    gcongr
    linarith
  have hfirst : 4 * N ≤ (2 * N) ^ 2 := by nlinarith [mul_nonneg hN₀ (show 0 ≤ N - 1 by linarith)]
  calc
    _ ≤ (2 * N) ^ 2 * (((K * e) * (2 * N) ^ 2) ^ C) :=
      mul_le_mul hfirst (pow_le_pow_left₀ hp₀ hp C) (pow_nonneg hp₀ _) (sq_nonneg _)
    _ = (K * e) ^ C * (2 * N) ^ a := by
      rw [mul_pow (K * (e : ℝ)), ← pow_mul]
      calc
        _ = (K * e) ^ C * ((2 * N) ^ (2 * C) * (2 * N) ^ 2) := by ring
        _ = _ := by rw [← pow_add]
    _ ≤ (2 * N) ^ e * (2 * N) ^ a := mul_le_mul_of_nonneg_right (hdom.trans hbase) (by positivity)
    _ = (2 * N) ^ d := (pow_add _ _ _).symm

/-- A single absolute exponent yields a polynomially bounded dyadic tensor
degree for every ambient degree. The inequality is the arithmetic needed to
improve the approximation factor after ascent and descent. -/
theorem uniform_dyadic_gain (C : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, 2 ≤ n →
      let base : ℕ := 2 ^ Nat.clog 2 (2 * n)
      let D : ℕ := base ^ (4 * d)
      let p : ℝ := 2 * n * (Nat.clog 2 (2 * D) : ℝ)
      D ≤ (4 * n) ^ (4 * d) ∧ 4 * n * p ^ C ≤ (base : ℝ) ^ d := by
  obtain ⟨d, hd, h⟩ := uniform_tensor_exponent C
  refine ⟨d, hd, ?_⟩
  intro n hn
  let l := Nat.clog 2 (2 * n)
  let base : ℕ := 2 ^ l
  let D := base ^ (4 * d)
  change D ≤ (4 * n) ^ (4 * d) ∧
    4 * (n : ℝ) * (2 * (n : ℝ) * (Nat.clog 2 (2 * D) : ℝ)) ^ C ≤ (base : ℝ) ^ d
  have hlo : 2 * n ≤ base := Nat.le_pow_clog (by decide) _
  have hlt : 2 ^ (l - 1) < 2 * n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have hl : 1 ≤ l := by
    by_contra! he
    have hlz : l = 0 := by omega
    simp [base, hlz] at hlo
    omega
  have hhi : base ≤ 4 * n := calc
    base = (2 ^ (l - 1)) * 2 := by
      dsimp [base]
      rw [← pow_succ, Nat.sub_add_cancel hl]
    _ ≤ 4 * n := by omega
  have hlog : Nat.clog 2 (2 * D) = l * (4 * d) + 1 := by
    dsimp [D, base]
    rw [← pow_mul, ← pow_succ', Nat.clog_pow 2 _ (by decide)]
  have hclass : (2 : ℝ) * n ≤ base := by exact_mod_cast hlo
  have hcast : (Nat.clog 2 (2 * D) : ℝ) ≤ 4 * (d : ℝ) * l + 2 := by
    rw [hlog]
    push_cast
    linarith only [show (l : ℝ) * (4 * (d : ℝ)) = 4 * (d : ℝ) * l by ring]
  refine ⟨Nat.pow_le_pow_left hhi _, ?_⟩
  calc
    _ ≤ 4 * (n : ℝ) * (2 * (n : ℝ) * (4 * (d : ℝ) * l + 2)) ^ C := by gcongr
    _ ≤ (2 * (n : ℝ)) ^ d := h n hn
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hclass _

end SubexponentialFiltration
