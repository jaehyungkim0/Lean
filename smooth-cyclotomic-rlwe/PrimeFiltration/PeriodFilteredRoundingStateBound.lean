import PrimeFiltration.PeriodFilteredRoundingCenterCost

namespace PrimeFiltration.OneField
open QL Matrix

variable {α : Type} [LinearOrder α] {n r : ℕ} {s : α → ℕ}

/-- Recomputing a center grows coefficient magnitudes by a fixed factor
depending on the original matrices and dimensions. -/
theorem writtenFilteredCenter_abs_le
    (B : Finset α) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (L : (b : α) → Fin r → Fin r → Fin (s b) → ℚ)
    (P : (b : α) → Fin (s b) → Fin r → Fin r → ℚ)
    (χ : (b : α) → Fin (s b) → Fin n → ℚ) (a : α) {H M : ℚ}
    (hH : 1 ≤ H) (hM : 1 ≤ M)
    (hB : (B.card : ℚ) ≤ H)
    (hs : ∀ b, (s b : ℚ) ≤ H)
    (hX : ∀ i j t, |X i j t| ≤ H) (hL : ∀ b i j k, |L b i j k| ≤ H)
    (hP : ∀ b k i j, |P b k i j| ≤ H) (hχ : ∀ b k t, |χ b k t| ≤ M)
    (k : Fin (s a)) (t : Fin n) :
    |writtenFilteredCenter B X L P χ a k t| ≤ ((r : ℚ)^2*H*(H+H^3*M))/2 := by
  have h0 : 0 ≤ H := by linarith
  have m0 : 0 ≤ M := by linarith
  let R := X - ∑ b ∈ B with b < a, periodRoundingLift (L b) (χ b)
  have oneLift (b : α) (i j : Fin r) :
      |periodRoundingLift (L b) (χ b) i j t| ≤ H^2 * M := by
    change |∑ l, L b i j l * χ b l t| ≤ _
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _l : Fin (s b), H*M := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hL b i j l) (hχ b l t) (abs_nonneg _) h0
      _ = (s b : ℚ) * (H*M) := by simp [nsmul_eq_mul]
      _ ≤ H^2*M := by rw [pow_two, mul_assoc]; exact mul_le_mul_of_nonneg_right (hs b) (by positivity)
  have count : ((B.filter (· < a)).card : ℚ) ≤ H :=
    (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans hB
  have residual (i j : Fin r) : |R i j t| ≤ H+H^3*M := by
    change |X i j t - (∑ b ∈ B with b < a, periodRoundingLift (L b) (χ b)) i j t| ≤ _
    simp only [Matrix.sum_apply, Finset.sum_apply]
    refine (abs_sub _ _).trans (add_le_add (hX i j t) ?_)
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _b ∈ B with _b < a, H^2*M := Finset.sum_le_sum fun b _ => oneLift b i j
      _ = ((B.filter (· < a)).card : ℚ) * (H^2*M) := by simp [nsmul_eq_mul]
      _ ≤ H*(H^2*M) := mul_le_mul_of_nonneg_right count (by positivity)
      _ = H^3*M := by ring
  have inner (i : Fin r) : |∑ j, P a k i j * R i j t| ≤ (r : ℚ)* (H * (H+H^3*M)) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _j : Fin r, H * (H+H^3*M) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hP a k i j) (residual i j) (abs_nonneg _) h0
      _ = _ := by simp [nsmul_eq_mul]
  have sumBound : |∑ i, ∑ j, P a k i j * R i j t| ≤ (r : ℚ)^2*H*(H+H^3*M) := by
    calc
      _ ≤ ∑ i : Fin r, |∑ j, P a k i j * R i j t| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _i : Fin r, (r : ℚ)*(H * (H+H^3*M)) := Finset.sum_le_sum fun i _ => inner i
      _ = _ := by simp [nsmul_eq_mul]; ring
  change |(1/2 : ℚ) * ∑ i, ∑ j, P a k i j * R i j t| ≤ _
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℚ))]
  calc
    _ ≤ (1/2 : ℚ) * ((r : ℚ)^2*H*(H+H^3*M)) :=
      mul_le_mul_of_nonneg_left sumBound (by norm_num)
    _ = _ := by ring

/-- A fixed geometric envelope covers every accepted prefix when the
coordinate errors of the calls are bounded independently of their centers. -/
theorem writtenFilteredUpdate_abs_le (B : Finset α)
    (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (L : (b : α) → Fin r → Fin r → Fin (s b) → ℚ)
    (P : (b : α) → Fin (s b) → Fin r → Fin r → ℚ)
    (χ : (b : α) → Fin (s b) → Fin n → ℚ) (a : α) (y : Fin (s a) → Fin n → ℚ) {H M : ℚ}
    (hH : 1 ≤ H) (hM : 1 ≤ M) (hr : (r : ℚ) ≤ H) (hB : (B.card : ℚ) ≤ H)
    (hs : ∀ b, (s b : ℚ) ≤ H) (hX : ∀ i j t, |X i j t| ≤ H) (hL : ∀ b i j k, |L b i j k| ≤ H)
    (hP : ∀ b k i j, |P b k i j| ≤ H) (hχ : ∀ b k t, |χ b k t| ≤ M)
    (herror : ∀ k t, |y k t - writtenFilteredCenter B X L P χ a k t| ≤ H)
    (b : α) (k : Fin (s b)) (t : Fin n) : |(Function.update χ a y) b k t| ≤ (4*H^6)*M := by
  have h0 : 0 ≤ H := by linarith
  have m0 : 0 ≤ M := by linarith
  have hPow (j : ℕ) : 1 ≤ H^j := one_le_pow₀ hH
  have common : H^6 * M ≤ (4*H^6)*M := by nlinarith [mul_nonneg (pow_nonneg h0 6) m0]
  by_cases h : b = a
  · subst b
    rw [Function.update_self]
    let c := writtenFilteredCenter B X L P χ a k t
    have hcenter : |c| ≤ H^6*M := by
      have raw := writtenFilteredCenter_abs_le B X L P χ a hH hM hB hs hX hL hP hχ k t
      have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : (0:ℚ) ≤ r) hr 2)
        (by positivity : 0 ≤ H*(H+H^3*M))
      have low : H ≤ H^3*M := by
        calc
          H = H * 1 := (mul_one H).symm
          _ ≤ H * (H^2*M) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (hPow 2) hM) h0
          _ = _ := by ring
      have mul := mul_le_mul_of_nonneg_left
        (show H+H^3*M ≤ 2*(H^3*M) by linarith) (pow_nonneg h0 3)
      calc
        _ ≤ ((r : ℚ)^2*H*(H+H^3*M))/2 := raw
        _ ≤ H^6*M := by nlinarith
    have base : H ≤ H^6*M := by
      calc
        H = H*1 := (mul_one H).symm
        _ ≤ H*(H^5*M) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (hPow 5) hM) h0
        _ = _ := by ring
    calc
      |y k t| = |y k t - c + c| := by rw [sub_add_cancel]
      _ ≤ |y k t-c| + |c| := abs_add_le _ _
      _ ≤ (4*H^6)*M := by
        have err : |y k t-c| ≤ H := herror k t
        nlinarith [err, hcenter, base, mul_nonneg (pow_nonneg h0 6) m0]
  · rw [Function.update_of_ne h]
    exact (hχ b k t).trans ((le_mul_of_one_le_left m0 (hPow 6)).trans common)

end PrimeFiltration.OneField
