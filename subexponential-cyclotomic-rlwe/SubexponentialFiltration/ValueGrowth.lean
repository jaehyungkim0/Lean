import SubexponentialFiltration.ValueSchedule

namespace SubexponentialFiltration

open Real

theorem valueRatio_minimum {n P A j₀ : ℕ} (hn : 1 ≤ n) (hP : 1 ≤ P) (hA : 1 ≤ A)
    (j : ℕ) : 1+1/(200*(n : ℝ)) ≤ (valueRatio P A n j₀ j : ℝ) := by
  have nr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have qb : 1/(200*(n : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  by_cases hj : j ≤ j₀
  · rw [valueRatio,ite_eq_left hj]
    push_cast
    have pp : (1 : ℝ) ≤ (P : ℝ)^5 := one_le_pow₀ (by exact_mod_cast hP)
    have aa : (1 : ℝ) ≤ (A : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hA)
    have h := one_le_mul_of_one_le_of_one_le pp aa
    nlinarith only [qb,h]
  · simp [valueRatio,hj]

/-- Before the switch the schedule grows by at least a factor two.
After the switch a single bound at the transition covers every
remaining call without requiring the slow segment to double. -/
theorem valueSchedule_growth {n P A j₀ J : ℕ}
    (hn : 1 ≤ n) (hP : 1 ≤ P) (hA : 1 ≤ A)
    (anchor : ((2*J : ℕ) : ℝ) ≤ binarySchedule A (valueRatio P A n j₀) j₀) :
    ∀ j, 2 ≤ j → j ≤ J → ((2*j : ℕ) : ℝ) ≤ binarySchedule A (valueRatio P A n j₀) (j-1) := by
  let r := valueRatio P A n j₀
  have rates j : (1 : ℝ) ≤ r j :=
    (le_add_of_nonneg_right (by positivity)).trans (valueRatio_minimum hn hP hA j)
  have base : (1 : ℝ) ≤ 4*(A : ℝ)^2 := by
    have a : (1 : ℝ) ≤ (A : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hA)
    linarith only [a]
  have step := binarySchedule_step (c := 1) (by norm_num) base (fun j _ => rates j)
  have mono : Monotone fun k => (binarySchedule A r k : ℝ) :=
    monotone_nat_of_le_succ (fun k => by simpa only [one_mul] using step k)
  have fast (k : ℕ) (hk : 2 ≤ k) (h0 : k ≤ j₀) : (2 : ℝ) ≤ r k := by
    have p : (1 : ℝ) ≤ (P : ℝ)^5 := one_le_pow₀ (by exact_mod_cast hP)
    have a : (1 : ℝ) ≤ (A : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hA)
    simp only [r,valueRatio,ite_eq_left h0,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat]
    nlinarith only [one_le_mul_of_one_le_of_one_le p a]
  have early (k : ℕ) : 1 ≤ k → k ≤ j₀ → 2*((k : ℝ)+1) ≤ binarySchedule A r k := by
    induction k with
    | zero => omega
    | succ k ih =>
      intro h₁ h₂
      cases k with
      | zero =>
        norm_num [binarySchedule]
        exact hA
      | succ t =>
        have old := ih (by omega : 1 ≤ t+1) (by omega : t+1 ≤ j₀)
        have prod := mul_le_mul (fast (t+2) (by omega) h₂) le_rfl
          (show (0 : ℝ) ≤ (binarySchedule A r (t+1) : ℝ) by linarith only [old, Nat.cast_nonneg (α := ℝ) (t+1)])
          (show 0 ≤ (r (t+2) : ℝ) from (rates _).trans' zero_le_one)
        change _ ≤ ((r (t+2)*binarySchedule A r (t+1) : ℚ) : ℝ)
        push_cast at old ⊢
        nlinarith only [old,prod,Nat.cast_nonneg (α := ℝ) t]
  intro j hj hjJ
  by_cases prev : j-1 ≤ j₀
  · have up := early (j-1) (by omega) prev
    rwa [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ j),← Nat.cast_two,← Nat.cast_mul] at up
  · exact (by exact_mod_cast Nat.mul_le_mul_left 2 hjJ : ((2*j : ℕ) : ℝ) ≤ ((2*J : ℕ) : ℝ)).trans
      (anchor.trans (mono (by omega : j₀ ≤ j-1)))

end SubexponentialFiltration
