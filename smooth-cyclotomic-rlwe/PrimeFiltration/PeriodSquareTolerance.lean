import PrimeFiltration.PeriodQuadricTolerance
import QL.P01.Maps.Root

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Square

/-- Use the exact squared epsilon of a square-root path in the upward
rational root. The coefficient contains the conductor and the logarithm
of the number of norming tests. -/
def writtenSquareTolerance (p n m : ℕ) (epsSq s : ℚ) : ℚ :=
  writtenRoundingTolerance p n m 1 (epsSq*s)

theorem writtenSquareTolerance_poly {Γ : Ctx} {p n m : Γ.ι → ℕ} {e s : Γ.ι → ℚ}
    (hp : Poly Γ p) (hn : Poly Γ n) (hm : Poly Γ m) (he : Poly Γ e) (hs : Poly Γ s) :
    Poly Γ fun i => writtenSquareTolerance (p i) (n i) (m i) (e i) (s i) :=
  writtenRoundingTolerance_poly hp hn hm (Poly.const 1) (he.rat_mul hs)

theorem writtenSquareTolerance_spec {δ : ℕ} {ν : Shape δ} [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (p n m : ℕ) (hn : 0 < n) (hm : 0 < m) (a : Path ν ν) {s : ℚ} (hs : 0 < s) :
    let ρ := writtenSquareTolerance p n m (epsRootSq a) s
    latticeRoundingTheta p n m * Real.sqrt s * epsRoot a ≤ ρ ∧
      (ρ : ℝ) ≤ periodQuadricErrorFactor p n m * epsRoot a * Real.sqrt s := by
  have epos := epsRootSq_pos a
  have bounds := writtenRoundingTolerance_spec p n m hn hm (ε := 1)
    (by norm_num) (mul_pos epos hs)
  have root : Real.sqrt (((epsRootSq a * s : ℚ) : ℝ)) = epsRoot a * Real.sqrt s := by
    rw [Rat.cast_mul, Real.sqrt_mul (Rat.cast_nonneg.2 epos.le), sqrt_epsRootSq]
  rw [root, Rat.cast_one, mul_one, mul_one] at bounds
  constructor
  · rw [mul_assoc, mul_comm (Real.sqrt s)]
    exact bounds.1
  · simpa only [writtenSquareTolerance, periodQuadricErrorFactor, mul_assoc] using bounds.2

end PrimeFiltration.OneField
