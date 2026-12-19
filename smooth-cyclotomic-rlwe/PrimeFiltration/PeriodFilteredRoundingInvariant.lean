import PrimeFiltration.PeriodFilteredRoundingStateSize
import PrimeFiltration.PeriodFilteredRoundingLoopCost

namespace PrimeFiltration.OneField
open QL Matrix

variable {α : Type} [LinearOrder α] {n : ℕ} {s : α → ℕ}

/-- The denominator grid is fixed by the data. Only the magnitude bound
grows with the length of the accepted prefix. -/
def FilteredRoundingGrid (H : ℚ) (d : α → ℕ) (j : ℕ)
    (χ : (a : α) → Fin (s a) → Fin n → ℚ) : Prop :=
  ∀ a k t, (χ a k t).den ∣ d a ∧ |χ a k t| ≤ (4*H^6)^j

omit [LinearOrder α] in
theorem filteredRoundingGrid_zero (H : ℚ) (d : α → ℕ) :
    FilteredRoundingGrid (n := n) (s := s) H d 0 (fun _ _ _ => 0) := by
  intro a k t
  simp

theorem filteredRoundingGrid_update {r : ℕ}
    (B : Finset α) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (L : (b : α) → Fin r → Fin r → Fin (s b) → ℚ)
    (P : (b : α) → Fin (s b) → Fin r → Fin r → ℚ) (a : α) (y : Fin (s a) → Fin n → ℚ)
    {χ : (b : α) → Fin (s b) → Fin n → ℚ} {H : ℚ} {d : α → ℕ} {j : ℕ}
    (hH : 1 ≤ H) (hr : (r : ℚ) ≤ H) (hB : (B.card : ℚ) ≤ H)
    (hs : ∀ b, (s b : ℚ) ≤ H)
    (hX : ∀ i j t, |X i j t| ≤ H) (hL : ∀ b i j k, |L b i j k| ≤ H)
    (hP : ∀ b k i j, |P b k i j| ≤ H)
    (prev : FilteredRoundingGrid H d j χ) (den : ∀ k t, (y k t).den ∣ d a)
    (err : ∀ k t, |y k t - writtenFilteredCenter B X L P χ a k t| ≤ H) :
    FilteredRoundingGrid H d (j+1) (Function.update χ a y) := by
  have pow : 1 ≤ 4*H^6 := by nlinarith [one_le_pow₀ hH (n := 6)]
  intro b k t
  refine ⟨?_, ?_⟩
  · by_cases h : b = a
    · subst b
      rw [Function.update_self]
      exact den k t
    · rw [Function.update_of_ne h]
      exact (prev b k t).1
  · rw [pow_succ, mul_comm]
    exact writtenFilteredUpdate_abs_le B X L P χ a y hH (one_le_pow₀ pow) hr hB hs hX hL hP
      (fun b k t => (prev b k t).2) err b k t

omit [LinearOrder α] in
theorem filteredRoundingGrid_mono {H : ℚ} (hH : 1 ≤ H) {d : α → ℕ} {χ : (a : α) → Fin (s a) → Fin n → ℚ}
    {i j : ℕ} (hij : i ≤ j) (h : FilteredRoundingGrid H d i χ) :
    FilteredRoundingGrid H d j χ := by
  have pow : 1 ≤ 4*H^6 := by nlinarith [one_le_pow₀ hH (n := 6)]
  exact fun a k t => ⟨(h a k t).1, (h a k t).2.trans (pow_le_pow_right₀ pow hij)⟩

end PrimeFiltration.OneField
