import PrimeFiltration.PeriodImprovementOuterThreshold
import PrimeFiltration.PeriodImprovementPullbackCost

namespace PrimeFiltration.OneField

open QL Matrix

/-- The scale of the raw majorant is independent of the sampled vectors and plane reply. -/
def writtenImprovementRawScale (Θ : ℕ) (a₀ s : ℚ) : ℚ :=
  let lam := periodQuadricLevel Θ s
  let a : ℚ := 3/2*a₀*(Θ : ℚ)^4
  let y : ℚ := 3*(Θ : ℚ)^11*(Θ : ℚ)^2*lam
  3*((Θ : ℚ)*lam) + 3*a*y

theorem writtenImprovementMajorant_scale {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (Θ : ℕ) (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) (S : WrittenImprovementSample n r)
    (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) :
    (writtenImprovementMajorant T Θ a₀ s q G χ S H).2.2 =
      writtenImprovementRawScale Θ a₀ s := rfl

theorem writtenImprovementRawScale_poly {Γ : Ctx} {Θ : Γ.ι → ℕ}
    {a₀ s : Γ.ι → ℚ} (hΘ : Poly Γ Θ) (ha₀ : Poly Γ a₀) (hs : Poly Γ s) :
    Poly Γ fun i => writtenImprovementRawScale (Θ i) (a₀ i) (s i) := by
  have R := hΘ.rat_natCast.rat_pow (Poly.un_const 11)
  have a := ((Poly.const (3/2 : ℚ)).rat_mul ha₀).rat_mul (hΘ.rat_natCast.rat_pow (Poly.un_const 4))
  have L := (periodQuadricScales_poly hΘ hs).snd.fst
  have y := (((Poly.const (3 : ℚ)).rat_mul R).rat_mul (hΘ.rat_natCast.rat_pow (Poly.un_const 2))).rat_mul L
  have a3 := (Poly.const (3 : ℚ)).rat_mul a
  exact (((Poly.const (3 : ℚ)).rat_mul (hΘ.rat_natCast.rat_mul L)).rat_add (a3.rat_mul y))

theorem resetMetric_den_le {n r : ℕ} {Q : ℕ} (hQ : 0 < Q) (s : ℚ)
    (G T : WrittenCovariance (n := n) (r := r)) (i j : Fin r) (k : Fin n) :
    (resetMetric Q s G T i j k).den ≤ 3*Q := by
  let z := gridNumerator Q (G i j k + s*T i j k)
  have e : ((3*Q : ℕ) : ℚ)*resetMetric Q s G T i j k = ((4*z : ℤ) : ℚ) := by
    change ((3*Q : ℕ) : ℚ)*(4/3 * ((z : ℚ)/Q)) = ((4*z : ℤ) : ℚ)
    have nz : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ.ne'
    push_cast
    field_simp
  apply Rat.den_le_of_mul_eq (z := 4*z) (by positivity)
  simpa only [mul_comm] using e

/-- Exact scale after a specified number of accepted outer rounds. -/
def periodImprovementIterateScale (Θ : ℕ) (initial : ℚ) (rounds : ℕ) : ℚ :=
  initial / (Θ : ℚ)^(2*rounds)

theorem periodImprovementIterateScale_succ (Θ : ℕ) (initial : ℚ) (rounds : ℕ) :
    periodImprovementIterateScale Θ initial (rounds+1) =
      periodImprovementIterateScale Θ initial rounds / (Θ : ℚ)^2 := by
  unfold periodImprovementIterateScale
  rw [Nat.mul_succ, pow_add, div_div]

theorem periodImprovementIterateScale_poly {Γ : Ctx} {Θ rounds : Γ.ι → ℕ} {initial : Γ.ι → ℚ}
    (hΘ : Poly Γ Θ) (hInitial : Poly Γ initial) (hRounds : PolyU Γ rounds) :
    Poly Γ fun i => periodImprovementIterateScale (Θ i) (initial i) (rounds i) :=
  hInitial.rat_div (hΘ.rat_natCast.rat_pow ((Poly.un_const 2).un_mul hRounds))

end PrimeFiltration.OneField
