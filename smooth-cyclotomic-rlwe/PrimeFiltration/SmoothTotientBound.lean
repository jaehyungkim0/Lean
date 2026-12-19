import PrimeFiltration.SmoothTotientTarget
import Mathlib.Analysis.Complex.ExponentialBounds

namespace PrimeFiltration

open Real

private theorem TotientSmooth.double {m : ℕ} {b : ℝ} (h : TotientSmooth m b) (hb : 2 ≤ b) :
    TotientSmooth (2*m) b := by
  intro q pq div
  by_cases even : 2 ∣ m
  · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two even] at div
    obtain two | prev := pq.dvd_mul.mp div
    · rw [(Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp two]
      simpa using hb
    · exact h q pq prev
  · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two even] at div
    exact h q pq (by simpa using div)

/-- Adjoining a fourth root of unity in the Hermitian reduction preserves any totient
smoothness bound of at least two. -/
theorem TotientSmooth.lcm_four {m : ℕ} {b : ℝ} (h : TotientSmooth m b) (hb : 2 ≤ b) :
    TotientSmooth (m.lcm 4) b := by
  intro q pq div
  apply (h.double hb).double hb q pq
  apply div.trans (Nat.totient_dvd_of_dvd (Nat.lcm_dvd _ _))
  · exact ⟨4, by ring⟩
  · exact ⟨m, by ring⟩

/-- Increasing the conductor by a factor of four and charging polynomial
preprocessing preserves the explicit exponential conductor budget. -/
theorem hermitian_conductor_cost {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (size : n ≤ 4*m)
    {b C : ℝ} (hb : 1 ≤ b) (hC : 0 ≤ C) (h : ℕ) :
    (m : ℝ)^h * exp (C * (b^2 * log (2*(n : ℝ)) + b^4)^2) ≤
      exp ((h + 4*C) * (b^2 * log (2*(m : ℝ)) + b^4)^2) := by
  let S := b^2 * log (2*(m : ℝ)) + b^4
  have mpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have logOne : 1 ≤ log (2*(m : ℝ)) := (le_log_iff_exp_le (by positivity)).mpr
    (exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ 2*m by omega)))
  have logN : log (2*(n : ℝ)) ≤ 2 * log (2*(m : ℝ)) := by
    rw [two_mul (log (2*(m : ℝ))), ← log_mul (by positivity : 2*(m : ℝ) ≠ 0) (by positivity)]
    apply log_le_log (by positivity)
    have hsize : (n : ℝ) ≤ 4*(m : ℝ) := by exact_mod_cast size
    have two : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [mul_nonneg mpos.le (sub_nonneg.mpr two)]
  have logSmall : log (m : ℝ) ≤ log (2*(m : ℝ)) := log_le_log mpos (by linarith)
  have base : log (2*(m : ℝ)) ≤ S := by
    dsimp [S]
    nlinarith [mul_nonneg (show 0 ≤ b^2-1 by nlinarith) (le_trans zero_le_one logOne), sq_nonneg (b^2)]
  have logCost : log (m : ℝ) ≤ S^2 := (logSmall.trans base).trans
    (by nlinarith [sq_nonneg (S-1), logOne.trans base])
  have upper : b^2 * log (2*(n : ℝ)) + b^4 ≤ 2*S := by
    dsimp [S]
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr logN), sq_nonneg (b^2)]
  have nonneg : 0 ≤ b^2 * log (2*(n : ℝ)) + b^4 := by
    have : 0 ≤ log (2*(n : ℝ)) := log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega))
    positivity
  have power : (m : ℝ)^h = exp ((h : ℝ) * log (m : ℝ)) := by rw [exp_nat_mul, exp_log mpos]
  rw [power, ← exp_add]
  apply exp_le_exp.mpr
  change (h : ℝ) * log (m : ℝ) + _ ≤ ((h : ℝ) + 4*C)*S^2
  nlinarith [mul_le_mul_of_nonneg_left logCost (Nat.cast_nonneg (α := ℝ) h),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nonneg upper 2) hC]

/-- Substituting a polylogarithmic bound for the step primes preserves the absolute
input-length exponent, including when the totient is one. -/
theorem smoothTotientFiltration_of_explicit
    (h : SmoothTotientFiltrationExplicit) : SmoothTotientFiltration := by
  obtain ⟨P, e, solve⟩ := h
  refine ⟨P, e, ?_⟩
  intro k A c hk hA hc
  obtain ⟨C, hC, run⟩ := solve k hk
  let a := max (2*A+1) (4*A)
  let u := 2*c
  refine ⟨C*(u^2+u^4)^2, 2*a, by dsimp [u]; positivity, by
    have := le_max_left (2*A+1) (4*A)
    dsimp [a]; linarith, ?_⟩
  intro m inst hm smooth K field nf cyc ζ root gens r N hr hkr U basis G rank gram κ data input given
  let L := log (2*(m : ℝ))
  have hL : 1 ≤ L := (le_log_iff_exp_le (by positivity)).2
    (exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ 2*m by omega)))
  have pos := zero_lt_one.trans_le hL
  have one : 1 ≤ L^A := one_le_rpow hL hA
  let b := max 2 ⌊c*L^A⌋₊
  have bound : (b : ℝ) ≤ u*L^A := by
    simp only [b, Nat.cast_max, Nat.cast_ofNat, max_le_iff]
    have fl := Nat.floor_le (show 0 ≤ c*L^A by positivity)
    dsimp [u]; constructor <;> nlinarith
  have sm : TotientSmooth m b := by
    intro q pq dq
    exact Nat.cast_le.mpr ((Nat.le_floor (show (q : ℝ) ≤ c * L^A from smooth q pq dq)).trans (le_max_right 2 _))
  have part (j : ℕ) : (b : ℝ)^j ≤ u^j * L^(A*j) := by
    simpa [mul_pow, rpow_mul pos.le] using pow_le_pow_left₀ (Nat.cast_nonneg b) bound j
  have term : (b : ℝ)^2*L + (b : ℝ)^4 ≤ (u^2+u^4)*L^a := by
    rw [add_mul]
    apply add_le_add
    · calc
        _ ≤ (u^2 * L^(A*(2:ℕ)))*L := mul_le_mul_of_nonneg_right (part 2) pos.le
        _ = u^2 * L^(2*A+1) := by rw [rpow_add_one pos.ne']; push_cast; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hL (le_max_left ..)) (sq_nonneg u)
    · exact (part 4).trans (by gcongr; dsimp [a]; linarith [le_max_right (2*A+1) (4*A)])
  have cost : C*((b : ℝ)^2*L+(b : ℝ)^4)^2 ≤ C*(u^2+u^4)^2*L^(2*a) := by
    rw [mul_comm 2 a, rpow_mul pos.le, rpow_two]
    calc
      _ ≤ C*((u^2+u^4)*L^a)^2 := by gcongr
      _ = _ := by ring
  obtain ⟨out, qubits, T, time, halts, correct⟩ :=
    run b (le_max_left ..) m hm sm K ζ root gens r N hr hkr U basis G rank gram κ input given
  refine ⟨out, fun fuel branch hb => (qubits fuel branch hb).trans ?_, T, time.trans ?_, halts, correct⟩ <;>
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr cost) (by positivity)

end PrimeFiltration
