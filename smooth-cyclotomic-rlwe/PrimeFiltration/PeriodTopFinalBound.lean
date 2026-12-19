import PrimeFiltration.PeriodTopPhysicalBudget

namespace PrimeFiltration.OneField

open QL QL.P01 Real

theorem periodSmoothSize_mono {p b b' : ℕ} (hp : 0 < p) (h : b ≤ b') :
    periodSmoothSize p b ≤ periodSmoothSize p b' := by
  unfold periodSmoothSize
  have one : (1:ℝ) ≤ 2*(p:ℝ) := by
    have pp : (1:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have le : (b:ℝ) ≤ b' := Nat.cast_le.2 h
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) b) le 2
  have fourth := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) b) le 4
  exact add_le_add (mul_le_mul_of_nonneg_right sq (log_nonneg one)) fourth

theorem periodTopBudgetRoom_exp (C a k : ℕ) :
    ∃ D : ℕ, ∀ (x : PeriodTopInstance) {b : ℕ}, x.input.rank ≤ k →
      2 ≤ b → periodTowerPrimeBound x.input.conductor ≤ b →
      (periodTopBudgetRoom C a x:ℝ) ≤ exp (D*periodSmoothSize x.input.conductor b) := by
  obtain ⟨H, high⟩ := periodTopHighRoom_le k
  let J := 4*(a*(2*C+2)+2)
  refine ⟨max H J,?_⟩
  intro x b rank hb smooth
  let p := x.input.conductor
  let S := periodSmoothSize p b
  have pos := periodSmoothSize_one_le x.prime.pos hb
  have mono {n : ℕ} (hn : n ≤ max H J) :
      exp (n*S) ≤ exp (↑(max H J)*S) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) (by linarith))
  by_cases rk : 2 ≤ x.input.rank
  · unfold periodTopBudgetRoom
    rw [dite_eq_left rk]
    change ((max (periodTopHighRoom ⟨x,rk⟩) (periodTopTowerShare C a ⟨x,rk⟩) : ℕ):ℝ) ≤ _
    rw [Nat.cast_max,max_le_iff]
    refine ⟨(high ⟨x,rk⟩ rank hb smooth).trans (mono (le_max_left _ _)),?_⟩
    have logtwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have bits := (periodSmoothBits_le_size (b := periodTowerPrimeBound p) x.prime.pos).trans
      (mul_le_mul_of_nonneg_left (periodSmoothSize_mono x.prime.pos smooth) (by norm_num : (0:ℝ) ≤ 4))
    have e : ((periodTopTowerExponent C a ⟨x,rk⟩ : ℕ):ℝ) ≤ J*S := by
      change (↑(periodTowerCapExponent C a p (periodTowerPrimeBound p)) : ℝ) ≤ _
      unfold periodTowerCapExponent J
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left bits
        (show 0 ≤ (a:ℝ)*(2*C+2)+2 by positivity)]
    have s : (periodTopTowerShare C a ⟨x,rk⟩ : ℝ) ≤ exp (J*S) := by
      unfold periodTopTowerShare
      rw [Nat.cast_pow,Nat.cast_ofNat,← exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul]
      exact exp_le_exp.mpr ((mul_le_of_le_one_right (Nat.cast_nonneg _) logtwo).trans e)
    exact s.trans (mono (le_max_right _ _))
  · rw [periodTopBudgetRoom,dite_eq_right rk]
    simpa only [Nat.cast_one] using (one_le_exp (mul_nonneg (Nat.cast_nonneg (max H J)) (by linarith : 0 ≤ S)))

theorem periodTopBudgetRoom_pos (C a : ℕ) (x : PeriodTopInstance) :
    0 < periodTopBudgetRoom C a x := by
  by_cases rk : 2 ≤ x.input.rank
  · rw [periodTopBudgetRoom,dite_eq_left rk]
    exact x.prime.pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  · rw [periodTopBudgetRoom,dite_eq_right rk]
    decide

theorem periodTopCompilerBound (C a : ℕ) (c : ℕ × ℕ) (k : ℕ) :
    ∃ K : ℕ, ∀ (x : PeriodTopInstance) {b : ℕ}, x.input.rank ≤ k →
      2 ≤ b → periodTowerPrimeBound x.input.conductor ≤ b → ∀ κ : ℕ,
      (budgetTime c (periodTopBudgetDegree C a x) 1 κ:ℝ) ≤
        exp (K*(periodSmoothSize x.input.conductor b)^2) * (1+κ+bitSize x.input)^c.2 := by
  obtain ⟨D,room⟩ := periodTopBudgetRoom_exp C a k
  refine ⟨c.1*(2*D+4)^2+64*c.2,?_⟩
  intro x b rank hb smooth κ
  let S := periodSmoothSize x.input.conductor b
  let W := periodTopBudgetRoom C a x
  let s := W.size
  have S1 : 1 ≤ S := periodSmoothSize_one_le x.prime.pos hb
  have W0 : 0 < W := periodTopBudgetRoom_pos C a x
  have logtwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have half : (1/2:ℝ) ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have logW : log (W:ℝ) ≤ D*S := by
    have h := log_le_log (Nat.cast_pos.2 W0) (room x rank hb smooth)
    rwa [log_exp] at h
  have sz : (s:ℝ)+2 ≤ (2*D+4)*S := by
    have L := log_le_log (by positivity : (0:ℝ) < (2:ℝ)^s)
      (show (2:ℝ)^s ≤ 2*(W:ℝ) from by exact_mod_cast Nat.two_pow_size_le_two_mul W0)
    rw [log_pow,log_mul (by norm_num : (2:ℝ) ≠ 0) (Nat.cast_ne_zero.2 W0.ne')] at L
    nlinarith only [L,logW,logtwo,S1,mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) s)]
  have count : (budget (periodTopBudgetDegree C a x) 1 : ℝ)^c.1 ≤
      exp (↑(c.1*(2*D+4)^2 : ℕ)*S^2) := by
    unfold periodTopBudgetDegree budget
    rw [Nat.log2_two_pow]
    simp only [one_pow,one_mul]
    change ((2^((s+1+1)^2) : ℕ):ℝ)^c.1 ≤ _
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul]
    apply exp_le_exp.mpr
    have sq := pow_le_pow_left₀ (show (0:ℝ) ≤ (s:ℝ)+2 by positivity) sz 2
    refine (mul_le_of_le_one_right (Nat.cast_nonneg _) logtwo).trans ?_
    push_cast
    rw [mul_pow] at sq
    nlinarith only [mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α := ℝ) c.1)]
  have κcap : (κ:ℝ)^c.2 ≤ (1+κ+bitSize x.input)^c.2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by have h : (0:ℝ) ≤ bitSize x.input := Nat.cast_nonneg _; linarith) _
  have const : (64:ℝ)^c.2 ≤ exp (↑(64*c.2 : ℕ)*S^2) := by
    rw [← exp_log (by norm_num : (0:ℝ) < 64),← exp_nat_mul]
    apply exp_le_exp.mpr
    have log64 : log 64 ≤ 64 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64)]
    have S2 : 1 ≤ S^2 := one_le_pow₀ S1
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left log64 (Nat.cast_nonneg (α := ℝ) c.2),
      mul_le_mul_of_nonneg_left S2 (show 0 ≤ (64:ℝ)*c.2 by positivity)]
  unfold budgetTime
  push_cast
  rw [mul_pow,← mul_assoc,show (↑c.1 * (2 * ↑D + 4) ^ 2 + 64 * ↑c.2) * S^2 =
    (↑c.1 * (2 * ↑D + 4) ^ 2) * S^2 + (64 * ↑c.2) * S^2 by ring,exp_add]
  push_cast at count const
  exact mul_le_mul (mul_le_mul count const (by positivity) (by positivity))
    κcap (by positivity) (by positivity)

end PrimeFiltration.OneField
