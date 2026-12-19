import SubexponentialFiltration.InstanceClocks

namespace SubexponentialFiltration

open QL QL.Sampler ResourceGrowth

theorem degreeExponents {N : ℕ} (hN : 2 ≤ N) :
    let L := Real.log (2*(N:ℝ))
    let S := Real.sqrt ((N:ℝ)*L)
    1 ≤ L^2 ∧ 1 ≤ S ∧ L^2 ≤ 8*S := by
  let L := Real.log (2*(N:ℝ))
  have n : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have lower : 1 ≤ L := by
    have pow : (4 : ℝ) ≤ 2*N := by linarith
    have lg := Real.log_le_log (by norm_num : (0 : ℝ) < 4) pow
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at lg
    linarith [Real.log_two_gt_d9]
  have square : 1 ≤ L^2 := by nlinarith only [lower, sq_nonneg (L-1)]
  obtain ⟨k,_,bound⟩ := block_parameter hN
  have pos : 0 ≤ (N:ℝ)/((chooseBlock N : ℕ):ℝ)*Real.log (2*((chooseBlock N : ℕ):ℝ)) := by
    have nk : 0 ≤ (chooseBlock N : ℝ) := Nat.cast_nonneg _
    have lg := Real.log_nonneg (show (1 : ℝ) ≤ 2*(chooseBlock N : ℝ) by exact_mod_cast (by omega : 1 ≤ 2*chooseBlock N))
    positivity
  exact ⟨square,Real.le_sqrt_of_sq_le (by nlinarith only [lower,n,mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr n)]),
    by linarith only [bound,pos,Nat.cast_nonneg (α := ℝ) (chooseBlock N)]⟩

set_option maxHeartbeats 2500000 in
theorem localClock_growth {ι : Type} {N size : ι → ℕ} {b : ι → ℝ}
    (hn : ∀ i, 2 ≤ N i) (hb : ∀ i, 0 ≤ b i) (written : ∀ i, (size i : ℝ) ≤ b i)
    (a : ClockCoefficients) (e₀ : ℕ × ℕ) (C cs : ℕ) :
    let Q i := Real.log (2*(N i:ℝ))^2
    let clocks i := instanceClocks a e₀ C cs (N i) (size i)
    ResourceGrowth Q b (fun i => (clocks i).localClock) ∧
      ResourceGrowth Q b (fun i => (clocks i).request) := by
  let Q i := Real.log (2*(N i:ℝ))^2
  have hx i : 1 ≤ Q i := (degreeExponents (hn i)).1
  have short : ResourceGrowth Q b size := length size written
  have B : ResourceGrowth Q b (fun i => 2*clockPolynomial a.request (size i)) :=
    mul (const hx 2) (mul (const hx (2^a.request.1)) (pow (add hx hb short (const hx 1)) a.request.2))
  have unitsGrowth : ResourceGrowth Q b (fun i => units (dimensionCap a.dimension (N i))) := by
    let c := 33*(a.dimension.1.size+a.dimension.2+1)^2+2^15
    refine ⟨9*c,0,by positivity,fun i => ?_⟩
    rw [pow_zero,mul_one]
    have unitsLe := polynomialDimension_units (C := a.dimension.1) (d := a.dimension.2)
      (show 0 < N i from (by decide : 0 < 2).trans_le (hn i)) (le_refl (dimensionCap a.dimension (N i)))
    have logLe := clog_le_three_log (a := 2*N i) (b := 2*N i) (by have h := hn i; omega) le_rfl
    push_cast at logLe
    have expLe : (Nat.clog 2 (2*N i) : ℝ)^2 ≤ 9*Q i := by
      have up := pow_le_pow_left₀ (Nat.cast_nonneg (Nat.clog 2 (2*N i))) logLe 2
      simpa only [mul_pow,show (3:ℝ)^2 = 9 by norm_num] using up
    calc
      _ ≤ ((2^(c*(Nat.clog 2 (2*N i))^2) : ℕ) : ℝ) := by exact_mod_cast unitsLe
      _ = Real.exp (((c*(Nat.clog 2 (2*N i))^2 : ℕ) : ℝ)*Real.log 2) := by
        rw [Nat.cast_pow,Nat.cast_ofNat,Real.exp_nat_mul,Real.exp_log (by norm_num)]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        refine (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])).trans ?_
        nlinarith only [mul_le_mul_of_nonneg_left expLe (Nat.cast_nonneg c)]
  have scale (j : ℕ) : ResourceGrowth Q b (fun i => stepsOf j (2*clockPolynomial a.request (size i))) :=
    pow (mul (const hx 8) B) (3*j)
  have pair := add hx hb (mul (scale C) unitsGrowth) (mul (scale e₀.2) (pow unitsGrowth e₀.1))
  refine ⟨(mul (const hx 2) (add hx hb pair (const hx 1))).mono ?_, B⟩
  intro i
  unfold instanceClocks samplerLocalCap
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)) _)

set_option maxHeartbeats 2300000 in
theorem totalClock_growth {ι : Type} {N size : ι → ℕ} {b : ι → ℝ}
    (hn : ∀ i, 2 ≤ N i) (hb : ∀ i, 0 ≤ b i) (written : ∀ i, (size i : ℝ) ≤ b i)
    (a : ClockCoefficients) (e₀ : ℕ × ℕ) (C cs : ℕ) :
    let S i := Real.sqrt ((N i:ℝ)*Real.log (2*(N i:ℝ)))
    let clocks i := instanceClocks a e₀ C cs (N i) (size i)
    ResourceGrowth S b (fun i => (clocks i).readWidth) ∧
      ResourceGrowth S b (fun i => (clocks i).totalClock) := by
  let S i := Real.sqrt ((N i:ℝ)*Real.log (2*(N i:ℝ)))
  have hx i : 1 ≤ S i := (degreeExponents (hn i)).2.1
  have ratio i := (degreeExponents (hn i)).2.2
  obtain ⟨requestR,requestB⟩ := localClock_growth hn hb written a e₀ C cs
  have R := requestR.changeExponent (by norm_num : (0:ℝ) ≤ 8) hb ratio
  have B := requestB.changeExponent (by norm_num : (0:ℝ) ≤ 8) hb ratio
  have H : ResourceGrowth S b (fun i => hostEnvelope a.tower (N i)) :=
    ⟨(a.tower+1)*2000,0,by positivity,fun i => by simpa only [pow_zero,mul_one] using hostEnvelope_exp a.tower (hn i)⟩
  have short : ResourceGrowth S b size := length size written
  have Cpoly (d : ℕ × ℕ) {s : ι → ℕ} (hs : ResourceGrowth S b s) :
      ResourceGrowth S b (fun i => clockPolynomial d (s i)) :=
    mul (const hx (2^d.1)) (pow (add hx hb hs (const hx 1)) d.2)
  have W := add hx hb (mul (const hx 2) (Cpoly a.output (add hx hb short H))) (const hx 1)
  have E := mul (Cpoly a.events short) H
  have room := add hx hb (add hx hb (add hx hb (add hx hb (mul (const hx 2) short) H)
    (pow B (2*cs))) (pow B cs)) (const hx 2)
  have T := mul (add hx hb E (const hx 1)) (pow room a.trusted)
  exact ⟨W,mul (const hx 3) (mul (add hx hb (const hx 3) (mul (const hx 3) R)) T)⟩

end SubexponentialFiltration
