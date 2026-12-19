import PrimeFiltration.PeriodRankOneChain

namespace PrimeFiltration.RankOne
open QL

/-- A rational upper bound preserved by the scale update. -/
def periodScaleCap (p n : ℕ) (s : ℚ) : ℚ :=
  max s ((320*(p : ℚ)*n*(periodRootLog n : ℚ))^2)

theorem periodScaleCap_poly {Γ : Ctx} {p n : Γ.ι → ℕ} {s : Γ.ι → ℚ}
    (hp : Poly Γ p) (hn : Poly Γ n) (hs : Poly Γ s) :
    Poly Γ fun i => periodScaleCap (p i) (n i) (s i) := by
  have hL : Poly Γ fun i => periodRootLog (n i) :=
    ((Poly.const 20).nat_mul hn).nat_log2.nat_add (Poly.const 1)
  unfold periodScaleCap
  exact hs.rat_max (((((Poly.const 320).rat_mul hp.rat_natCast).rat_mul hn.rat_natCast).rat_mul
    hL.rat_natCast).rat_pow (Poly.un_const 2))

theorem periodRootUpdate_le_cap (p n : ℕ) (hp : 0 < p) (hn : 0 < n)
    {s seed : ℚ} (hs : 0 < s) (bound : s ≤ periodScaleCap p n seed) :
    20 * periodRootTolerance p n s ≤ periodScaleCap p n seed := by
  let A := 320*(p : ℝ)*n*(periodRootLog n : ℝ)
  let B := (periodScaleCap p n seed : ℝ)
  have sq : A^2 ≤ B := by
    push_cast [A, B, periodScaleCap]
    exact le_max_right _ _
  have A0 : 0 ≤ A := by positivity
  have L1 : (1 : ℝ) ≤ periodRootLog n := by
    have le : 1 ≤ periodRootLog n := Nat.succ_le_succ (Nat.zero_le _)
    exact_mod_cast le
  have L : √(periodRootLog n : ℝ) ≤ (periodRootLog n : ℝ) := by
    apply (Real.sqrt_le_left (zero_le_one.trans L1)).2
    rw [pow_two]
    exact le_mul_of_one_le_right (by positivity) L1
  have h : (s : ℝ) ≤ B := Rat.cast_le.2 bound
  have B0 : 0 ≤ B := (Rat.cast_nonneg.2 hs.le).trans h
  have tol := (periodRootTolerance_spec p n hp hn hs).2.2
  have le : ((20*periodRootTolerance p n s : ℚ) : ℝ) ≤ B := by
    calc
      _ ≤ (320*(p : ℝ)*n*√(periodRootLog n : ℝ)) * √(s : ℝ) := tol
      _ ≤ A * √B := mul_le_mul (mul_le_mul_of_nonneg_left L (by positivity))
        (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _) A0
      _ ≤ √B * √B := by
        have sqBound := (Real.sqrt_le_sqrt sq)
        rw [Real.sqrt_sq A0] at sqBound
        exact mul_le_mul_of_nonneg_right sqBound (Real.sqrt_nonneg _)
      _ = B := Real.mul_self_sqrt B0
  exact Rat.cast_le.1 le

theorem periodRootScale_small {Γ : Ctx} {p n : Γ.ι → ℕ} {s : Γ.ι → ℚ}
    (hp : Poly Γ p) (hn : Poly Γ n) (hs : Poly Γ s) :
    Small Γ (fun _ => ℚ) fun i q => 0 ≤ q ∧ q ≤ periodScaleCap (p i) (n i) (s i) ∧ q.den ∣ (s i).den := by
  let B i := periodScaleCap (p i) (n i) (s i)
  have hB : Poly Γ B := periodScaleCap_poly hp hn hs
  refine (Small.rat hs.leafCount hB.leafCount).mono ?_
  intro i q h
  exact ⟨(Nat.le_of_dvd (s i).pos h.2.2).trans (den_lt_two_pow_leafCount (s i)).le,
    (abs_of_nonneg h.1).trans_le (h.2.1.trans ((le_abs_self (B i)).trans (rat_abs_lt_two_pow_leafCount (B i)).le))⟩

end PrimeFiltration.RankOne
