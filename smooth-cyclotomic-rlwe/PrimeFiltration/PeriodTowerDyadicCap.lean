import PrimeFiltration.PeriodTowerRoomUniform
import PrimeFiltration.PeriodTowerRunResources

namespace PrimeFiltration.OneField

open QL Real

private theorem half_le_log_two : (1/2 : ℝ) ≤ log 2 := by
  have lo := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at lo
  linarith

/-- The room and all fixed polynomials in that room fit a power of two
whose exponent is linear in the smoothness parameter. -/
theorem periodTowerDyadicCap (a : ℕ) :
    ∃ C : ℕ, ∀ {p b : ℕ}, 0 < p → 2 ≤ b → periodTowerPrimeBound p ≤ b →
    ∃ M s : ℕ, (M+2)^a ≤ 2^s ∧ (s : ℝ) ≤ C * periodSmoothSize p b ∧
      2*periodSmoothSize p b ≤ s ∧
      ∀ k (q : PeriodTowerQuery (k+1)), q.1.conductor = p → periodTowerProperRoom q ≤ M := by
  obtain ⟨c,room⟩ := periodTowerProperRoom_le
  refine ⟨2*(a*(c+2)+1)+1,?_⟩
  intro p b hp hb hbound
  let S := periodSmoothSize p b
  let M := ⌊exp (c*S)⌋₊
  let x := (2:ℝ) * (a*(c+2)+1) * S
  let s := ⌈x⌉₊
  have S1 : 1 ≤ S := periodSmoothSize_one_le hp hb
  have S0 : 0 ≤ S := by linarith
  have ec : 1 ≤ exp (c*S) := one_le_exp (by positivity)
  have m2 : (M:ℝ)+2 ≤ exp ((c+2)*S) := by
    have floor : (M : ℝ) ≤ exp (c*S) := Nat.floor_le (exp_pos _).le
    have extra : (3:ℝ) ≤ exp (2*S) := (show 3 ≤ 2*S+1 by linarith).trans (add_one_le_exp _)
    calc
      _ ≤ 3*exp (c*S) := by linarith
      _ ≤ exp (2*S)*exp (c*S) := mul_le_mul_of_nonneg_right extra (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have xs : x ≤ s := Nat.le_ceil x
  have xpos : 0 ≤ x := by dsimp [x]; positivity
  have sC : (s:ℝ) ≤ (↑(2*(a*(c+2)+1)+1) : ℝ)*S := by
    have upper := (Nat.ceil_lt_add_one xpos).le
    dsimp [s,x] at upper
    push_cast
    nlinarith only [upper,S1]
  have ds : 2*S ≤ (s:ℝ) := by
    refine le_trans ?_ xs
    dsimp [x]
    nlinarith only [S0, mul_nonneg (show 0 ≤ (a:ℝ)*(c+2) by positivity) S0]
  refine ⟨M,s,?_,sC,ds,?_⟩
  · have hlog : (a:ℝ)*((c+2)*S) ≤ (s:ℝ)*log 2 := by
      calc
        _ ≤ (s:ℝ)/2 := by dsimp [x] at xs; nlinarith only [xs,S0]
        _ ≤ _ := by simpa only [div_eq_mul_inv,one_div,one_mul] using
          (mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg s))
    have hExp : ((M:ℝ)+2)^a ≤ (2:ℝ)^s := by
      calc
        _ ≤ exp ((c+2)*S)^a := pow_le_pow_left₀ (by positivity) m2 _
        _ = exp ((a:ℝ)*((c+2)*S)) := (exp_nat_mul _ _).symm
        _ ≤ exp ((s:ℝ)*log 2) := exp_le_exp.mpr hlog
        _ = _ := by rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast hExp
  · intro k q eq
    apply Nat.le_floor
    simpa only [eq,S] using room q hb (eq.symm ▸ hbound)

theorem periodTowerTime_exp_bound {p b s e k B A : ℕ} (hp : 0 < p) (hb : 2 ≤ b)
    (depth : k ≤ s) (cap : (s:ℝ) ≤ A * periodSmoothSize p b) :
    (periodTowerTime (2^s) e k B : ℝ) ≤ (B^e+1) *
      exp ((A^2*(e+1)+2*A : ℕ) * (periodSmoothSize p b)^2) := by
  let S := periodSmoothSize p b
  have S1 : 1 ≤ S := periodSmoothSize_one_le hp hb
  have s2 : (s:ℝ)^2 ≤ ((A:ℝ)*S)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) cap _
  have s' : (s:ℝ) ≤ A*S^2 :=
    cap.trans (mul_le_mul_of_nonneg_left (by nlinarith only [S1,mul_nonneg (sub_nonneg.2 S1) (show 0 ≤ S by linarith)]) (Nat.cast_nonneg _))
  let j := s+(s*(e+1)+1)*s
  have jbound : (j:ℝ) ≤ ((A^2*(e+1)+2*A : ℕ) : ℝ)*S^2 := by
    dsimp [j]
    push_cast
    have r := mul_le_mul_of_nonneg_right s2 (show 0 ≤ (e:ℝ)+1 by positivity)
    nlinarith only [r,s']
  have log2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have je : (2:ℝ)^j ≤ exp (((A^2*(e+1)+2*A : ℕ) : ℝ)*S^2) := by
    rw [← exp_log (by norm_num : (0:ℝ) < 2), ← exp_nat_mul]
    exact exp_le_exp.mpr ((mul_le_of_le_one_right (Nat.cast_nonneg _) log2).trans jbound)
  have h := (Nat.le_succ _).trans (periodTowerTime_quadratic s e k B depth)
  have hc : (periodTowerTime (2^s) e k B : ℝ) ≤ ((B:ℝ)^e+1)*(2:ℝ)^j := by exact_mod_cast h
  exact hc.trans (mul_le_mul_of_nonneg_left je (by positivity))

end PrimeFiltration.OneField
