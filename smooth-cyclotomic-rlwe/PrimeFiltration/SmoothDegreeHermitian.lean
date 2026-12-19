import PrimeFiltration.SmoothTotientHermitianExtension
import PrimeFiltration.SmoothTotientCap

namespace PrimeFiltration

open NumberField Module Algebra

/-- The maximal real subfield of a CM extension of relative degree at most two
has degree dividing the degree of the original field. This is the degree
comparison used in equation (42) of the revised manuscript. -/
theorem cmReal_degree_dvd {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsScalarTower ℚ F L]
    [IsCMField L] (h : finrank F L ≤ 2) :
    finrank ℚ (maximalRealSubfield L) ∣ finrank ℚ F := by
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  have pos : 0 < finrank F L := finrank_pos
  have rel : finrank F L ∣ 2 := by
    have cases : finrank F L = 1 ∨ finrank F L = 2 := by omega
    rcases cases with h | h <;> simp [h]
  have real := finrank_mul_finrank ℚ (maximalRealSubfield L) L
  rw [IsQuadraticExtension.finrank_eq_two (maximalRealSubfield L) L] at real
  have whole := finrank_mul_finrank ℚ F L
  have div : finrank ℚ L ∣ finrank ℚ F * 2 := by
    rw [← whole]
    exact Nat.mul_dvd_mul_left _ rel
  rw [← real] at div
  exact Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) div

/-- Hermitian realification preserves any intrinsic prime-factor bound. -/
theorem cmReal_degree_smooth {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsScalarTower ℚ F L]
    [IsCMField L] (h : finrank F L ≤ 2) {b : ℝ}
    (smooth : DegreeSmooth (finrank ℚ F) b) :
    DegreeSmooth (finrank ℚ (maximalRealSubfield L)) b :=
  smooth.of_dvd (cmReal_degree_dvd h)

end PrimeFiltration
