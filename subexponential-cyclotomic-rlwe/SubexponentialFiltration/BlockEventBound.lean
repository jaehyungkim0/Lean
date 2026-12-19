import SubexponentialFiltration.DyadicBudget
import SubexponentialFiltration.Recursion

namespace SubexponentialFiltration

open Real

theorem clog_le_three_log {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    (Nat.clog 2 a : ℝ) ≤ 3 * Real.log (b : ℝ) := by
  have ha' : (1 : ℝ) < a := by exact_mod_cast ha
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ (a : ℝ) by exact_mod_cast show 2 ≤ a by omega)
  have logpos := Real.log_pos ha'
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 (a : ℝ) by positivity)
  have same : ⌈Real.logb 2 (a : ℝ)⌉₊ = Nat.clog 2 a :=
    Real.natCeil_logb_natCast 2 a
  rw [same] at hceil
  have abr := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < a)) (Nat.cast_le.mpr hab)
  -- The extra unit from taking a ceiling is absorbed using the lower bound log 2.
  have log2upper : (2 : ℝ)/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogb' : Real.logb 2 (a : ℝ) ≤ (3/2) * Real.log (a : ℝ) := by
    rw [Real.logb, div_le_iff₀ (by positivity : 0 < Real.log 2)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr log2upper) logpos.le]
  linarith

/-- A binary exponent controlling both the classical block and the
recursive event allowance, expressed using only the ambient degree. -/
def scheduledEnvelopeIndex (c N : ℕ) : ℕ :=
  let k := chooseBlock N
  let l := Nat.clog 2 (2*N)
  let q := (2*N/k+1)*Nat.clog 2 (k+1)
  c*(2*(20*l+40+2*q)+3*l)+k+3

theorem scheduledEnvelopeIndex_le (c : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (scheduledEnvelopeIndex c N : ℝ) * Real.log 2 ≤
      (c+1)*2000*Real.sqrt ((N : ℝ)*Real.log (2*N)) := by
  let L := Real.log (2*(N:ℝ))
  let t := Real.sqrt ((N:ℝ)*L)
  let k := chooseBlock N
  let l := Nat.clog 2 (2*N)
  let q := (2*N/k+1)*Nat.clog 2 (k+1)
  obtain ⟨k2,kN,bound⟩ := block_parameter hN
  have kR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have lg : 0 ≤ Real.log (2*(k:ℝ)) := Real.log_nonneg (by exact_mod_cast show 1 ≤ 2*k by omega)
  have lq : (l : ℝ) ≤ 3*L := by
    simpa only [L,l,Nat.cast_mul,Nat.cast_ofNat] using
      clog_le_three_log (a := 2*N) (b := 2*N) (by omega) le_rfl
  have logk : (Nat.clog 2 (k+1) : ℝ) ≤ 3*Real.log (2*(k:ℝ)) := by
    simpa using clog_le_three_log (a := k+1) (b := 2*k) (by omega) (by omega)
  have divcap : ((2*N/k : ℕ) : ℝ) ≤ 2*(N:ℝ)/k := by
    apply (le_div_iff₀ kR).2
    exact_mod_cast (Nat.div_mul_le_self (2*N) k).trans (Nat.le_refl _)
  have logle : Real.log (2*(k:ℝ)) ≤ L := Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr kN) (by norm_num))
  have qcap : (q : ℝ) ≤ 6*((N:ℝ)/k)*Real.log (2*(k:ℝ))+3*L := by
    dsimp [q]
    push_cast
    calc
      _ ≤ (2*(N:ℝ)/k+1)*(3*Real.log (2*(k:ℝ))) :=
        mul_le_mul (by linarith) logk (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by rw [mul_div_assoc]; nlinarith only [logle]
  have oneL : 1 ≤ L := by
    have p : 2 ≤ (N : ℝ) := by exact_mod_cast hN
    have z := Real.log_le_log (by norm_num : (0:ℝ) < 4) (by linarith : (4:ℝ) ≤ 2*N)
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at z
    linarith [Real.log_two_gt_d9]
  have qN : 0 ≤ (N:ℝ)/k*Real.log (2*(k:ℝ)) := by positivity
  change (k:ℝ) + (N:ℝ)/k * Real.log (2*(k:ℝ)) + L^2 ≤ 8*t at bound
  have LL : L ≤ L^2 := by nlinarith only [oneL, mul_nonneg (sub_nonneg.mpr oneL) (show 0 ≤ L by linarith)]
  have cap : ((2*(20*l+40+2*q)+3*l : ℕ) : ℝ) ≤ 2000*t := by
    push_cast
    linarith only [lq,qcap,oneL,LL,bound,kR,qN]
  have three : (3 : ℝ) ≤ 3*t := by
    have small : (1 : ℝ) ≤ t := by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [oneL, (show (2 : ℝ) ≤ N by exact_mod_cast hN),
        mul_nonneg (show (0 : ℝ) ≤ (N:ℝ)-2 from sub_nonneg.mpr (by exact_mod_cast hN))
          (show 0 ≤ L-1 by linarith)]
    linarith
  change ((c*(2*(20*l+40+2*q)+3*l)+k+3 : ℕ) : ℝ) * Real.log 2 ≤ _
  refine (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])).trans ?_
  push_cast at cap ⊢
  nlinarith only [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg c),bound,qN,sq_nonneg L,three,
    show 0 ≤ t by positivity]

/-- For the written block choice, both the recursive event count and the
number two to the block rank fit in the same subexponential budget. -/
theorem blockEventBound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N n m : ℕ}, 2 ≤ N → n ≤ N → m ≤ 2*N^2 →
      ((scheduledPlaneEvents N n m (chooseBlock N) * 2^(chooseBlock N) : ℕ) : ℝ) ≤
        Real.exp (C * Real.sqrt ((N : ℝ) * Real.log (2*N))) := by
  obtain ⟨c,events⟩ := scheduledPlaneEvents_uniform
  refine ⟨(c+1)*2000,by positivity,?_⟩
  intro N n m hN hn hm
  let k := chooseBlock N
  let l := Nat.clog 2 (2*N)
  let q := (2*N/k+1)*Nat.clog 2 (k+1)
  have seed := (seedExponent_le (n := n) (m := m) (k := k) hN hn hm).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (Nat.clog 2 (k+1))
      (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left 2 hn)) 1))) _)
  calc
    _ ≤ ((2^(c*(2*seedExponent n m k+3*l)+k) : ℕ) : ℝ) := by
      exact_mod_cast (by rw [pow_add]; exact Nat.mul_le_mul_right (2^k) (events hN hn hm) :
        scheduledPlaneEvents N n m k*2^k ≤ 2^(c*(2*seedExponent n m k+3*l)+k))
    _ ≤ ((2^scheduledEnvelopeIndex c N : ℕ) : ℝ) := by
      gcongr
      apply Nat.le_add_right_of_le
      gcongr
    _ = Real.exp ((scheduledEnvelopeIndex c N : ℝ)*Real.log 2) := by
      rw [Nat.cast_pow,Nat.cast_ofNat,Real.exp_nat_mul,Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr (scheduledEnvelopeIndex_le c hN)

end SubexponentialFiltration
