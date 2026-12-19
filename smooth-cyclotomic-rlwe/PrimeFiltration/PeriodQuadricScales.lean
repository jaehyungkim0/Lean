import PrimeFiltration.PeriodQuadricTolerance

namespace PrimeFiltration.OneField
open QL RankOne

/-- Written value of the weighted approximation bound of the current form. -/
def periodQuadricMass (Θ : ℕ) (s : ℚ) : ℚ := s/(Θ : ℚ)^22

/-- Upward rational square root for the starting covariance scale. -/
def periodQuadricRoot (Θ : ℕ) (s : ℚ) : ℚ :=
  rootAbove ((Θ : ℚ) * periodQuadricMass Θ s) 2 1

def periodQuadricLevel (Θ : ℕ) (s : ℚ) : ℚ := (periodQuadricRoot Θ s)^2

def periodQuadricCenterScale (Θ : ℕ) (s : ℚ) : ℚ := (Θ : ℚ)^12 * periodQuadricRoot Θ s

theorem periodQuadricScales_poly {Γ : Ctx} {Θ : Γ.ι → ℕ} {s : Γ.ι → ℚ}
    (hΘ : Poly Γ Θ) (hs : Poly Γ s) :
    Poly Γ fun i => (periodQuadricMass (Θ i) (s i), periodQuadricLevel (Θ i) (s i),
      periodQuadricCenterScale (Θ i) (s i)) := by
  have mass := hs.rat_div (hΘ.rat_natCast.rat_pow (Poly.un_const 22))
  have root := Poly.rootAbove (hΘ.rat_natCast.rat_mul mass) (Poly.un_const 2) (Poly.const 1)
  exact mass.mk ((root.rat_pow (Poly.un_const 2)).mk
    ((hΘ.rat_natCast.rat_pow (Poly.un_const 12)).rat_mul root))

theorem periodQuadricScales_spec {Θ : ℕ} (hΘ : 0 < Θ) {s : ℚ} (hs : 0 < s) :
    let x := periodQuadricMass Θ s
    let lam := periodQuadricLevel Θ s
    let I := periodQuadricCenterScale Θ s
    0 < x ∧ 0 < lam ∧ 0 < I ∧ (Θ : ℝ) * x ≤ lam ∧
    (lam : ℝ) ≤ 4 * (Θ : ℝ) * x ∧ (Θ : ℝ) * Real.sqrt s ≤ I := by
  let x := periodQuadricMass Θ s
  let μ := periodQuadricRoot Θ s
  let B : ℝ := (Θ : ℝ) * (x : ℝ)
  have hΘq : (0 : ℚ) < Θ := by exact_mod_cast hΘ
  have hΘR : (0 : ℝ) < Θ := by exact_mod_cast hΘ
  have hΘOne : (1 : ℝ) ≤ Θ := by exact_mod_cast (Nat.succ_le_iff.2 hΘ)
  have xPos : 0 < x := div_pos hs (pow_pos hΘq _)
  have xR : (0 : ℝ) < x := Rat.cast_pos.2 xPos
  have bPos : 0 < B := mul_pos hΘR xR
  have rootSq : Real.sqrt B ^ 2 = (((Θ : ℚ) * x : ℚ) : ℝ) := by
    simpa only [Rat.cast_mul, Rat.cast_natCast, B] using Real.sq_sqrt bPos.le
  have h := rootAbove_spec (Real.sqrt_pos.2 bPos) (a := 2) (p := 1)
    (by decide) (by decide) rootSq
  have leRoot : Real.sqrt B ≤ (μ : ℝ) := by
    apply le_of_lt
    simpa only [μ, periodQuadricRoot, B, Rat.cast_mul, Rat.cast_natCast] using h.1
  have rootBound : (μ : ℝ) ≤ 2 * Real.sqrt B := by
    simpa only [μ, periodQuadricRoot, B, Rat.cast_mul, Rat.cast_natCast, Nat.cast_one,
      div_one, one_add_one_eq_two] using h.2
  have rootPos : 0 < μ := Rat.cast_pos.1 ((Real.sqrt_pos.2 bPos).trans_le leRoot)
  have sEq : (s : ℝ) = (Θ : ℝ)^22 * x := by
    dsimp [x, periodQuadricMass]
    push_cast
    field_simp
  have sqrtS : Real.sqrt s = (Θ : ℝ)^11 * Real.sqrt x := by
    rw [sEq, Real.sqrt_mul (by positivity), show (Θ : ℝ)^22 = ((Θ : ℝ)^11)^2 by ring,
      Real.sqrt_sq (by positivity)]
  refine ⟨xPos, pow_pos rootPos _, mul_pos (pow_pos hΘq _) rootPos, ?_, ?_, ?_⟩
  · change B ≤ ((μ^2 : ℚ) : ℝ)
    rw [Rat.cast_pow, ← Real.sq_sqrt bPos.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) leRoot 2
  · change ((μ^2 : ℚ) : ℝ) ≤ 4 * (Θ : ℝ) * x
    rw [Rat.cast_pow]
    calc
      _ ≤ (2 * Real.sqrt B)^2 := pow_le_pow_left₀ (Rat.cast_nonneg.2 rootPos.le) rootBound 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt bPos.le]; dsimp [B]; ring
  · have rootX : Real.sqrt x ≤ μ :=
      (Real.sqrt_le_sqrt (by simpa only [B, one_mul] using mul_le_mul_of_nonneg_right hΘOne xR.le)).trans leRoot
    change (Θ : ℝ) * Real.sqrt s ≤ (((Θ : ℚ)^12 * μ : ℚ) : ℝ)
    rw [sqrtS, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, ← mul_assoc,
      show (Θ : ℝ) * (Θ : ℝ)^11 = (Θ : ℝ)^12 by ring]
    exact mul_le_mul_of_nonneg_left rootX (by positivity)

end PrimeFiltration.OneField
