import SubexponentialFiltration.AscentParameters

namespace SubexponentialFiltration

open Real

/-- The scale of degree (2j), after removing the factor (X^{2j}).
All scales are written rationals. -/
def binarySchedule (A : ℕ) (ratio : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => 4*(A : ℚ)^2
  | j+2 => ratio (j+2)*binarySchedule A ratio (j+1)

def gainRatio (P A j : ℕ) : ℚ :=
  1600*(P : ℚ)^5*(A : ℚ)^2/binaryAspectMultiplier (2*j)

def valueRatio (P A n j₀ j : ℕ) : ℚ :=
  if j ≤ j₀ then 1600*(P : ℚ)^5*(A : ℚ)^2 else 1+1/(200*(n : ℚ))

theorem gainRatio_bounds {P A j : ℕ} (hj : 1 ≤ j) :
    800*(P : ℝ)^5*(A : ℝ)^2/√(2*(j : ℝ)) ≤ (gainRatio P A j : ℝ) ∧
    (gainRatio P A j : ℝ) ≤ 1600*(P : ℝ)^5*(A : ℝ)^2/√(2*(j : ℝ)) := by
  obtain ⟨_, hlo, hhi⟩ := binaryAspectMultiplier_spec (show 1 ≤ 2*j by omega)
  push_cast at hlo hhi
  have hp : (0 : ℝ) < binaryAspectMultiplier (2*j) := (by positivity : 0 < √(2*(j : ℝ))).trans_le hlo
  constructor
  · have h := div_le_div_of_nonneg_left (show 0 ≤ 1600*(P : ℝ)^5*(A : ℝ)^2 by positivity) hp hhi
    rw [show 1600*(P : ℝ)^5*(A : ℝ)^2/(2*√(2*(j : ℝ))) =
      800*(P : ℝ)^5*(A : ℝ)^2/√(2*(j : ℝ)) by ring] at h
    simpa [gainRatio] using h
  · unfold gainRatio
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlo

theorem valueRatio_step {P A n j₀ j : ℕ} (hj : 1 ≤ j)
    (large : 800*(P : ℝ)^5*(A : ℝ)^2 ≤ √(2*(j₀ : ℝ))) :
    800*(P : ℝ)^5*(A : ℝ)^2/√(2*(j : ℝ)) ≤ (valueRatio P A n j₀ j : ℝ) := by
  by_cases small : j ≤ j₀
  · have hR : 1 ≤ √(2*(j : ℝ)) := Real.one_le_sqrt.mpr (by
      have h : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith)
    unfold valueRatio
    rw [ite_eq_left small]
    push_cast
    refine (div_le_self (by positivity) hR).trans ?_
    nlinarith only [show (0 : ℝ) ≤ (P : ℝ)^5*(A : ℝ)^2 by positivity]
  · unfold valueRatio
    rw [ite_eq_right small]
    push_cast
    have hi : √(2*(j₀ : ℝ)) ≤ √(2*(j : ℝ)) := by gcongr; exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge small)
    exact ((div_le_one (by positivity)).mpr (large.trans hi)).trans (le_add_of_nonneg_right (by positivity))

theorem binarySchedule_pos {A : ℕ} (hA : 0 < A) {r : ℕ → ℚ}
    (rp : ∀ j ≥ 2, 0 < r j) (j : ℕ) : 0 < binarySchedule A r j := by
  induction j with
  | zero => simp [binarySchedule]
  | succ j ih =>
    cases j with
    | zero => simp only [binarySchedule]; positivity
    | succ t => exact mul_pos (rp (t+2) (by omega)) ih

theorem binarySchedule_step {A : ℕ} {r : ℕ → ℚ} {c : ℝ} (hc : 0 < c)
    (base : c ≤ 4*(A : ℝ)^2) (rates : ∀ j ≥ 2, c ≤ (r j : ℝ)) :
    ∀ j, c*(binarySchedule A r j : ℝ) ≤ binarySchedule A r (j+1) := by
  have hA : 0 < A := by
    by_contra! no
    have eq : A = 0 := by omega
    simp [eq] at base
    linarith
  have pos := binarySchedule_pos hA (fun j hj => Rat.cast_pos.mp (hc.trans_le (rates j hj)))
  intro j
  cases j with
  | zero => simpa [binarySchedule] using base
  | succ j =>
    change _ ≤ ((r (j+2)*binarySchedule A r (j+1) : ℚ) : ℝ)
    rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_right (rates (j+2) (by omega)) (Rat.cast_nonneg.mpr (pos (j+1)).le)

theorem binarySchedule_decay {A n : ℕ} (hn : 1 ≤ n) {r : ℕ → ℚ}
    (base : 1+1/(200*(n : ℝ)) ≤ 4*(A : ℝ)^2)
    (rates : ∀ j ≥ 2, 1+1/(200*(n : ℝ)) ≤ (r j : ℝ)) {i j : ℕ} (le : i ≤ j) :
    (binarySchedule A r i : ℝ) ≤
      (binarySchedule A r j : ℝ)*Real.exp (-((j-i : ℕ) : ℝ)/(400*n)) := by
  let c := 1/(200*(n : ℝ))
  have hp : 0 < c := by dsimp [c]; positivity
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one (by positivity)]
    linarith
  have hlog : c/2 ≤ Real.log (1+c) := calc
    _ ≤ 2*c/(c+2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr h1)]
    _ ≤ _ := Real.le_log_one_add_of_nonneg hp.le
  have exp : Real.exp (1/(400*(n : ℝ))) ≤ 1+c := by
    rw [show (1 : ℝ)/(400*n) = c/2 by dsimp [c]; ring, ← Real.exp_log (by positivity : 0 < 1+c)]
    exact Real.exp_le_exp.mpr hlog
  have hA : 0 < A := by
    by_contra! no
    have eq : A = 0 := by omega
    rw [eq] at base
    have : (0 : ℝ) ≤ 1/(200*(n : ℝ)) := hp.le
    push_cast at base
    nlinarith
  have pos (k : ℕ) : (0 : ℝ) < binarySchedule A r k :=
    Rat.cast_pos.mpr (binarySchedule_pos hA (fun j hj =>
      Rat.cast_pos.mp ((show 0 < 1+c by positivity).trans_le (rates j hj))) k)
  have step (k : ℕ) := binarySchedule_step (show 0 < 1+c by positivity) base rates k
  have grow (k : ℕ) : Real.exp (1/(400*(n : ℝ)))*(binarySchedule A r k : ℝ) ≤ binarySchedule A r (k+1) :=
    (mul_le_mul_of_nonneg_right exp (pos k).le).trans (step k)
  have iter (d : ℕ) : Real.exp (d/(400*(n : ℝ)))*(binarySchedule A r i : ℝ) ≤ binarySchedule A r (i+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.cast_succ,add_div,Real.exp_add,Nat.add_succ]
      calc
        _ = Real.exp (1/(400*(n : ℝ))) *
            (Real.exp (d/(400*(n : ℝ)))*(binarySchedule A r i : ℝ)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)).trans (grow (i+d))
  have hi := iter (j-i)
  rw [Nat.add_sub_of_le le] at hi
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hi)

theorem gainSchedule_factorial {A P : ℕ} (hA : 0 < A) (hP : 0 < P) (j : ℕ) :
    (binarySchedule A (gainRatio P A) j : ℝ)^2 * ((2 : ℝ)^j * (j.factorial : ℝ)) ≤
      ((1600*(P : ℝ)^5*(A : ℝ)^2)^2)^j := by
  have pos (i : ℕ) : (0 : ℝ) ≤ binarySchedule A (gainRatio P A) i :=
    Rat.cast_nonneg.mpr (binarySchedule_pos hA (fun k _ => by
      have hp : 0 < binaryAspectMultiplier (2*k) := by unfold binaryAspectMultiplier; positivity
      unfold gainRatio; positivity) i).le
  have h := ascent_factorial (fun i => (binarySchedule A (gainRatio P A) i : ℝ))
    (C := 1600*(P : ℝ)^5*(A : ℝ)^2) pos ?_ j
  · simpa [binarySchedule] using h
  · intro i
    cases i with
    | zero =>
      simp only [binarySchedule,Nat.cast_zero,zero_add,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_natCast,
        Rat.cast_one,mul_one]
      apply (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).2
      have hp : (1 : ℝ) ≤ P := by exact_mod_cast hP
      have hs : √(2 : ℝ) ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
      have a : (1 : ℝ) ≤ (P : ℝ)^5 := one_le_pow₀ hp
      calc
        _ ≤ 4*(A : ℝ)^2*2 := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 8*(A : ℝ)^2 := by ring
        _ ≤ (1600*(P : ℝ)^5)*(A : ℝ)^2 := mul_le_mul_of_nonneg_right
          (by linarith only [a]) (sq_nonneg _)
        _ = _ := by ring
    | succ i =>
      change ((gainRatio P A (i+2)*binarySchedule A (gainRatio P A) (i+1) : ℚ) : ℝ) ≤ _
      rw [Rat.cast_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using
        (gainRatio_bounds (P := P) (A := A) (show 1 ≤ i+2 by omega)).2) (pos _)

end SubexponentialFiltration
