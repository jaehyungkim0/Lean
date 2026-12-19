import PrimeFiltration.PeriodSchedulerSetting
import PrimeFiltration.PeriodImprovementOuterSpec
import QL.Num.Round.Log

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Boot Real RankOne

/-- Scalar requirements for the written improvement, with the actual field
degree and tableau rank. -/
structure PeriodSchedulerImprovementBudget (p n δ g j r Θ : ℕ) : Prop where
  rounding : 4 * latticeRoundingTheta p n (nZ δ (2*j)) * (2 : ℝ) ^ tg δ g ≤ Θ
  shape : 32 * periodQuadricErrorFactor p n (nZ δ (2*j)) ≤ Θ
  sketch : 6 * (tableauRoundCount r (cLow δ) : ℝ) *
    (sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ) : ℝ)^2 + 1 ≤ Θ
  count : (32768 * (p : ℝ)^2 * n)^2 ≤ Θ
  tail : (2 : ℝ)^(2*tg δ g) * log (80*(n : ℝ)*nZ δ (2*j)) *
    (128*(p : ℝ)^2*(n : ℝ)^2) ≤ Θ

private theorem castLog2_le (x : ℕ) : (x.log2 : ℝ) ≤ 2 * log x := by
  rcases x.eq_zero_or_pos with rfl | pos
  · simp
  have h : (0 : ℝ) < x := Nat.cast_pos.2 pos
  refine (Real.log2_bounds x).1.trans ?_
  rw [logb, div_le_iff₀ (log_pos one_lt_two)]
  have log0 := log_nonneg (by exact_mod_cast pos : (1 : ℝ) ≤ x)
  nlinarith [Real.log_two_gt_d9]

set_option maxHeartbeats 2200000 in
theorem periodSchedulerImprovementBudget_of {p n δ g j r Θ : ℕ} {Δ : ℝ}
    (hp : 0 < p) (hn : 0 < n) (hr : 0 < r)
    (hz : 0 < nZ δ (2*j)) (hΔ : 32 ≤ Δ)
    (pd : (p : ℝ) ≤ Δ) (nd : (n : ℝ) ≤ Δ)
    (net : log ((n : ℝ)*nZ δ (2*j)) ≤ Δ^3) (rank : log r ≤ Δ^3)
    (cut : (cLow δ : ℝ) ≤ Δ^10) (hΘ : Δ^182 ≤ Θ) :
    PeriodSchedulerImprovementBudget p n δ g j r Θ := by
  let t := tg δ g
  let c := cLow δ
  let z := nZ δ (2*j)
  let s := sketchBatchSize n (3*z) t c
  have d1 : 1 ≤ Δ := by linarith
  have dp : 0 < Δ := by linarith
  have c1 : (1 : ℝ) ≤ c := by unfold c cLow; exact_mod_cast Nat.one_le_two_pow
  have z1 : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have tt : (2 : ℝ)^(2*t) ≤ (c : ℝ) := by
    unfold c cLow t
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ one_le_two (by have := four_mul_tg_le (δ := δ) (g := g); omega)
  have t' : (2 : ℝ)^t ≤ Δ^10 :=
    (pow_le_pow_right₀ one_le_two (by omega : t ≤ 2*t)).trans (tt.trans cut)
  have logC : log (c : ℝ) ≤ 10*Δ := by
    have h := Real.log_le_log (zero_lt_one.trans_le c1) cut
    rw [log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h, log_le_self dp.le]
  have cube : Δ ≤ Δ^3 := by simpa using pow_le_pow_right₀ d1 (show 1 ≤ 3 by decide)
  have logs (k : ℝ) (kp : 0 < k) (kl : k ≤ 128) :
      log (k * n * z) ≤ 2 * Δ^3 := by
    rw [mul_assoc, log_mul kp.ne' (by positivity)]
    have small : log k ≤ Δ^3 := by
      have h : Δ ≤ Δ^2 := by simpa using pow_le_pow_right₀ d1 (show 1 ≤ 2 by decide)
      nlinarith only [log_le_self kp.le, kl, hΔ, h, cube, show 1024 ≤ Δ^2 by nlinarith]
    linarith only [small,net]
  have hpow (k : ℕ) (le : k ≤ 182) : Δ^k ≤ (Θ : ℝ) :=
    (pow_le_pow_right₀ d1 le).trans hΘ
  have root1 : √(log (20 * (n : ℝ) * z)) ≤ Δ^2 := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, (logs 20 (by norm_num) (by norm_num)).trans ?_⟩
    rw [← pow_mul]
    nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ Δ by linarith) (show 0 ≤ Δ^3 by positivity), pow_succ Δ 3]
  have root2 : √(periodRootLog (n*z) : ℝ) ≤ Δ^2 := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have logBound : log ((20*(n*z) : ℕ) : ℝ) ≤ 2 * Δ^3 := by
      push_cast
      rw [← mul_assoc]
      exact logs 20 (by norm_num) (by norm_num)
    have x := (castLog2_le (20*(n*z))).trans (mul_le_mul_of_nonneg_left
      logBound (by norm_num : (0 : ℝ) ≤ 2))
    have x' : ((20*(n*z)).log2 : ℝ) ≤ 4 * Δ^3 := by linarith only [x]
    unfold periodRootLog
    push_cast
    rw [← pow_mul]
    nlinarith only [x', show 1 ≤ Δ^3 from one_le_pow₀ d1,
      mul_le_mul_of_nonneg_right (show 5 ≤ Δ by linarith) (show 0 ≤ Δ^3 by positivity), pow_succ Δ 3]
  have const2 : (32768 : ℝ) ≤ Δ^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 32) hΔ 3]
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold latticeRoundingTheta
    calc
      _ ≤ Δ * Δ * Δ * (Δ^2) * Δ^10 := by
        rw [show (4 : ℝ) * (8 * (p : ℝ) * n * √(log (20 * n * z))) * 2^t =
            32 * (p : ℝ) * n * √(log (20 * n * z)) * 2^t by ring]
        gcongr
      _ = Δ^15 := by ring
      _ ≤ _ := hpow 15 (by decide)
  · unfold periodQuadricErrorFactor
    calc
      _ ≤ Δ^2 * Δ * Δ * Δ^2 := by
        rw [show (32 : ℝ) * (16 * (p : ℝ) * n * √(periodRootLog (n*z) : ℝ)) =
          512 * (p : ℝ) * n * √(periodRootLog (n*z) : ℝ) by ring]
        gcongr
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 32) hΔ 2]
      _ = Δ^6 := by ring
      _ ≤ _ := hpow 6 (by decide)
  · let a := (16*(n+1)*(3*z+1)).log2 + 1
    have nplus : (n : ℝ) + 1 ≤ 2*n := by linarith
    have zplus : 3*(z : ℝ)+1 ≤ 4*z := by linarith
    have loga : log (16*(n+1)*(3*z+1) : ℕ) ≤ 2*Δ^3 := by
      refine (log_le_log (by positivity) ?_).trans (logs 128 (by norm_num) le_rfl)
      push_cast
      calc
        _ ≤ (16 : ℝ)*(2*n)*(4*z) := by gcongr
        _ = _ := by ring
    have aBound : (a : ℝ)+1 ≤ Δ^4 := by
      have h := (castLog2_le (16*(n+1)*(3*z+1))).trans (mul_le_mul_of_nonneg_left loga
        (by norm_num : (0 : ℝ) ≤ 2))
      dsimp only [a]
      push_cast
      nlinarith only [h, show 1 ≤ Δ^3 from one_le_pow₀ d1,
        mul_le_mul_of_nonneg_right (show 6 ≤ Δ by linarith) (show 0 ≤ Δ^3 by positivity), pow_succ Δ 3]
    have cplus : (c : ℝ)+1 ≤ Δ^11 := by
      nlinarith only [cut, show 1 ≤ Δ^10 from one_le_pow₀ d1,
        mul_le_mul_of_nonneg_right (show 2 ≤ Δ by linarith) (show 0 ≤ Δ^10 by positivity), pow_succ Δ 10]
    have tc : (2 : ℝ)^(2*t+6) ≤ Δ^12 := by
      rw [pow_add, show 12 = 10+2 by decide, pow_add]
      gcongr
      · exact tt.trans cut
      · norm_num
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 32) hΔ 2]
    have sBound : (s : ℝ) ≤ Δ^62 := by
      have expansion : (s : ℝ) = (64 * (2 : ℝ)^(2*t+6) * (128 * ((c : ℝ)+1)) * ((a : ℝ)+1))^2 := by
        simp only [s, sketchBatchSize, a, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      rw [expansion]
      calc
        _ ≤ (Δ^2 * Δ^12 * (Δ^2 * Δ^11) * Δ^4)^2 := by
          gcongr <;> nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 32) hΔ 2]
        _ = _ := by ring
    have logR : log (48*r*(c+1) : ℕ) ≤ 2*Δ^3 := by
      have cp : (c : ℝ)+1 ≤ 2*c := by linarith
      have le : (↑(48*r*(c+1)) : ℝ) ≤ 96*(r : ℝ)*c := by
        push_cast
        calc _ ≤ 48*(r : ℝ)*(2*c) := by gcongr
            _ = 96*r*c := by ring
      refine (log_le_log (by positivity) le).trans ?_
      rw [mul_assoc, log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity)]
      have grow : 96 + 10*Δ ≤ Δ^3 := by
        have a : (32 : ℝ)^2 ≤ Δ^2 := pow_le_pow_left₀ (by norm_num) hΔ 2
        nlinarith only [a, mul_le_mul_of_nonneg_right a dp.le, hΔ]
      linarith only [log_le_self (show (0 : ℝ) ≤ 96 by norm_num), grow, rank, logC]
    have round : (tableauRoundCount r c : ℝ) ≤ Δ^4 := by
      have h := (castLog2_le (48*r*(c+1))).trans (mul_le_mul_of_nonneg_left logR
        (by norm_num : (0 : ℝ) ≤ 2))
      unfold tableauRoundCount
      push_cast
      nlinarith only [h, show 1 ≤ Δ^3 from one_le_pow₀ d1,
        mul_le_mul_of_nonneg_right (show 5 ≤ Δ by linarith) (show 0 ≤ Δ^3 by positivity), pow_succ Δ 3]
    change 6 * (tableauRoundCount r c : ℝ) * (s : ℝ)^2 + 1 ≤ Θ
    calc
      _ ≤ Δ * Δ^4 * (Δ^62)^2 + 1 := by
        gcongr
        linarith
      _ ≤ Δ^130 := by
        have h : 1 ≤ Δ^129 := one_le_pow₀ d1
        have h' := mul_le_mul_of_nonneg_right (show 2 ≤ Δ by linarith) (show 0 ≤ Δ^129 by positivity)
        have eq : Δ * Δ^4 * (Δ^62)^2 = Δ^129 := by ring
        rw [eq, pow_succ' Δ 129]
        linarith only [h,h']
      _ ≤ _ := hpow 130 (by decide)
  · calc
      _ ≤ (Δ^3 * Δ^2 * Δ)^2 := by gcongr
      _ = Δ^12 := by ring
      _ ≤ _ := hpow 12 (by decide)
  · have logpos : 0 ≤ log (80 * (n : ℝ) * z) :=
      log_nonneg (by nlinarith [mul_le_mul n1 z1 (by norm_num) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have tail : log (80 * (n : ℝ) * z) ≤ Δ^4 := (logs 80 (by norm_num) (by norm_num)).trans (by
      rw [pow_succ' Δ 3]
      gcongr
      linarith)
    have k : (128 : ℝ) ≤ Δ^2 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 32) hΔ 2]
    calc
      _ ≤ Δ^10 * Δ^4 * (Δ^2*Δ^2*Δ^2) := by gcongr; exact tt.trans cut
      _ = Δ^20 := by ring
      _ ≤ _ := hpow 20 (by decide)

end PrimeFiltration.OneField
