import PrimeFiltration.PeriodSketchBudget

namespace PrimeFiltration

open QL OneField

/-- Choose a simultaneous projection precision and mesh for the conductor-short basis. -/
def smoothSketchExponent (m n r : ℕ) (G M loss : ℚ) : ℕ :=
  sketchBudgetExponent (n*m) n (r * (1 + (n*m)^n)) G M loss

theorem smoothSketchExponent_poly {Γ : Ctx} {m n r : Γ.ι → ℕ} {G M loss : Γ.ι → ℚ}
    (hm : Poly Γ m) (hn : PolyU Γ n) (hr : Poly Γ r) (hG : Poly Γ G)
    (hM : Poly Γ M) (hLoss : Poly Γ loss) :
    PolyU Γ fun i => smoothSketchExponent (m i) (n i) (r i) (G i) (M i) (loss i) := by
  let p := hn.toPoly.nat_mul hm
  exact sketchBudgetExponent_poly p hn.toPoly (hr.nat_mul ((Poly.const 1).nat_add (p.nat_pow hn))) hG hM hLoss

theorem smoothSketchExponent_correct (m n r : ℕ) (G M loss : ℚ)
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hLoss : 0 < loss) {x : ℝ} (hx : 0 ≤ x) (upper : x ≤ (M : ℝ)) :
    let q := smoothSketchExponent m n r G M loss
    let Q := 2^q
    (((n*m : ℕ) : ℝ) * ((n : ℝ) * ((2⁻¹ : ℝ)^q * (√((r : ℝ)*(G : ℝ)) + r) +
      ((n : ℝ)*m)^n * ((r : ℝ) * (2⁻¹ : ℝ)^q))) + ((n*m : ℕ) : ℝ) / (2 * (Q : ℕ))) * x ≤ (loss : ℝ) := by
  intro q Q
  let R := r * (1 + (n*m)^n)
  have H0 : 0 ≤ ((n : ℝ)*m)^n := by positivity
  have Rval : (R : ℝ) = r * (1 + ((n : ℝ)*m)^n) := by simp [R]
  have rR : (r : ℝ) ≤ R := by rw [Rval]; nlinarith [mul_nonneg (Nat.cast_nonneg r) H0]
  have hRoot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right rR (show (0 : ℝ) ≤ G by exact_mod_cast hG))
  have hHeight : ((n : ℝ)*m)^n * (r : ℝ) ≤ 2 * R := by
    rw [Rval]
    nlinarith [mul_nonneg (Nat.cast_nonneg r) H0]
  apply le_trans _ (sketchBudgetExponent_correct (n*m) n R G M loss hG hM hLoss hx upper)
  change (_ + _) * x ≤ (((n*m : ℕ) : ℝ) * ((n : ℝ) *
    ((2⁻¹ : ℝ)^q * (√((R : ℝ)*(G : ℝ)) + R) + 2 * ((R : ℝ) * (2⁻¹ : ℝ)^q))) + _) * x
  rw [← mul_assoc (((n : ℝ)*m)^n), ← mul_assoc (2 : ℝ)]
  gcongr
  exact le_rfl

end PrimeFiltration
