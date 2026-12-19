import PrimeFiltration.PeriodSketchHalf

namespace PrimeFiltration.OneField
open QL Real

/-- A batch count meeting both sign-tail bounds, with dependence on the
number of tests only through its binary length. -/
def sketchBatchSize (n M t c : ℕ) : ℕ :=
  let a := (16*(n+1)*(M+1)).log2 + 1
  (64 * 2^(2*t+6) * (128*(c+1)) * (a+1))^2

theorem sketchBatchSize_poly {Γ : Ctx} {n M t c : Γ.ι → ℕ} (hn : Poly Γ n) (hM : Poly Γ M)
    (ht : PolyU Γ t) (hc : Poly Γ c) :
    Poly Γ fun i => sketchBatchSize (n i) (M i) (t i) (c i) := by
  have twoT : PolyU Γ fun i => 2*t i+6 :=
    ((Poly.un_const 2).un_mul ht).un_add (Poly.un_const 6)
  have places := (Poly.const (16 : ℕ)).nat_mul (hn.nat_add (Poly.const 1))
  have card := places.nat_mul (hM.nat_add (Poly.const 1))
  have a := card.nat_log2.nat_add (Poly.const 1)
  have scale := (Poly.const (64 : ℕ)).nat_mul ((Poly.const (2 : ℕ)).nat_pow twoT)
  have eps := (Poly.const (128 : ℕ)).nat_mul (hc.nat_add (Poly.const 1))
  have root := (scale.nat_mul eps).nat_mul (a.nat_add (Poly.const 1))
  exact (root.nat_mul root).congr fun _ => by simp only [sketchBatchSize, pow_two]

/-- The explicit batch meets the two logarithmic requirements of the
conditional half-acceptance theorem with the given cutoff and tolerance. -/
theorem sketchBatchSize_spec (n M t c : ℕ) {b : ℝ} (hb : 0 < b) :
    let s := sketchBatchSize n M t c
    let H := √((s : ℝ)*b) / 2^(t+2)
    let ε := (128*((c : ℝ)+1))⁻¹
    0 < s ∧ 0 ≤ H ∧ 0 < ε ∧ ε ≤ 4 ∧
      4*b*log (8*((n : ℝ)+1)*((M : ℝ)+1)*(s+1)) ≤ H^2 ∧
      32*log (16*((n : ℝ)+1)*((M : ℝ)+1)) ≤ ε^2*s := by
  let a := (16*(n+1)*(M+1)).log2 + 1
  let K : ℝ := 2^(2*t+6)
  let C : ℝ := 128*((c : ℝ)+1)
  let y := 64*K*C*((a : ℝ)+1)
  let s := sketchBatchSize n M t c
  have s_pos : 0 < s := by dsimp [s, sketchBatchSize]; positivity
  have s_eq : (s : ℝ) = y^2 := by
    simp only [s, y, K, C, a, sketchBatchSize, Nat.cast_pow, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one]
  have K1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  have C1 : 1 ≤ C := by dsimp [C]; linarith [show (0 : ℝ) ≤ c by positivity]
  have a0 : (0 : ℝ) ≤ a := by positivity
  have yA : (a : ℝ) + 1 ≤ y := by
    dsimp only [y]
    refine le_mul_of_one_le_left (by positivity) ?_
    have low := one_le_mul_of_one_le_of_one_le K1 C1
    nlinarith [mul_nonneg (sub_nonneg.mpr K1) (sub_nonneg.mpr C1)]
  have y1 : 1 ≤ y := by linarith
  have rootA : log (16*((n : ℝ)+1)*((M : ℝ)+1)) ≤ a := by
    have posN : 16*(n+1)*(M+1) ≠ 0 := by positivity
    have hN := ((Nat.log2_lt posN).1 (Nat.lt_succ_self _)).le
    have hR : 16*((n : ℝ)+1)*((M : ℝ)+1) ≤ (2 : ℝ)^a := by exact_mod_cast hN
    refine (Real.log_le_log (by positivity) hR).trans ?_
    rw [Real.log_pow]
    exact mul_le_of_le_one_right a0 (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have log_s : log ((s : ℝ)+1) ≤ 2*y := by
    have comparison : (s : ℝ)+1 ≤ (y+1)^2 := by rw [s_eq]; nlinarith
    refine (log_le_log (by positivity) comparison).trans ?_
    rw [Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < y+1)
    push_cast
    linarith
  refine ⟨s_pos, by positivity, by positivity, ?_, ?_, ?_⟩
  · have h : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ C1
    exact h.trans (by norm_num)
  · have log_net : log (8*((n : ℝ)+1)*((M : ℝ)+1)*(s+1)) ≤ 3*y := by
      rw [Real.log_mul (by positivity) (by positivity)]
      have small : log (8*((n : ℝ)+1)*((M : ℝ)+1)) ≤ a :=
        (log_le_log (by positivity) (by gcongr; norm_num)).trans rootA
      linarith
    have long : 3*y ≤ (s : ℝ) / K := by
      apply (le_div_iff₀ (K1.trans_lt' zero_lt_one)).2
      rw [s_eq]
      have Kbound : 3*K ≤ y := by
        have mulBound : 1 ≤ C * ((a : ℝ)+1) := one_le_mul_of_one_le_of_one_le C1 (by linarith)
        have fit := mul_le_mul_of_nonneg_left mulBound (by linarith : 0 ≤ 64*K)
        dsimp only [y]
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr Kbound) (zero_le_one.trans y1)]
    have finish := mul_le_mul_of_nonneg_left (log_net.trans long) (by positivity : 0 ≤ 4*b)
    refine finish.trans_eq ?_
    rw [div_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    have eq : (t+2)*2 + 2 = 2*t+6 := by omega
    dsimp only [K]
    rw [← eq, pow_add]
    norm_num
    ring
  · have long : 32*(a : ℝ) ≤ (s : ℝ) / C^2 := by
      apply (le_div_iff₀ (by positivity : 0 < C^2)).2
      rw [s_eq]
      have h : 32*(a : ℝ) ≤ (64*K*((a : ℝ)+1))^2 := by
        have hv : 32*(a : ℝ) ≤ (64*((a : ℝ)+1))^2 := by nlinarith [sq_nonneg (a : ℝ)]
        have inner : (64 : ℝ) ≤ 64*K := by linarith
        exact hv.trans (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_right inner (by positivity)) _)
      have := mul_le_mul_of_nonneg_right h (sq_nonneg C)
      dsimp only [y]
      nlinarith only [this]
    have h := (mul_le_mul_of_nonneg_left rootA (by norm_num : 0 ≤ (32 : ℝ))).trans long
    simpa only [inv_pow, div_eq_mul_inv, mul_comm (s : ℝ)] using h

end PrimeFiltration.OneField
