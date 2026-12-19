import PrimeFiltration.SmoothTotientHermitianCoordinates
import QL.Lattice.Hermitian.Degree.Covolume

namespace PrimeFiltration

open QL NumberField Module

/-- An integral isometry under quadratic restriction of scalars doubles the module
rank and changes the normalized degree by an explicit affine function of rank. -/
theorem quadratic_restriction_rank_degree {E L : Type} [Field E] [NumberField E]
    [IsTotallyReal E] [Field L] [NumberField L] [Algebra E L]
    [Algebra.IsQuadraticExtension E L] {ι κ : Type} [Fintype ι] [Fintype κ]
    (h : Metric L ι ℂ) (g : Metric E κ ℝ)
    {X : Submodule (𝓞 L) (ι → L)} {Y : Submodule (𝓞 E) (κ → E)}
    (hX : X.FG) (hY : Y.FG) (e : X ≃ₗ[ℤ] Y)
    (isometry : ∀ x y : X, g.inner (e x) (e y) = h.inner x y) :
    moduleRank Y = 2 * moduleRank X ∧
      g.degree Y = 2 * (h.degree X + moduleRank X *
        (Real.log (intCovol E) / finrank ℚ E - Real.log (intCovol L) / finrank ℚ L)) := by
  classical
  have dim := finrank_mul_finrank ℚ E L
  rw [Algebra.IsQuadraticExtension.finrank_eq_two E L] at dim
  have rk := e.finrank_eq
  rw [finrank_int_eq_moduleRank_mul, finrank_int_eq_moduleRank_mul, ← dim] at rk
  have rank : moduleRank Y = 2 * moduleRank X := by
    apply Nat.eq_of_mul_eq_mul_right (finrank_pos : 0 < finrank ℚ E)
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using rk.symm
  have := finite_int_of_fg hX
  let b := finBasis ℤ X
  have vol : g.covol Y = h.covol X := by
    rw [← sq_eq_sq₀ (g.covol_pos hY).le (h.covol_pos hX).le, g.covol_sq (b.map e), h.covol_sq b]
    congr 1
    ext j k : 1
    exact isometry (b j) (b k)
  refine ⟨rank, ?_⟩
  rw [g.deg_eq_covol hY, h.deg_eq_covol hX, vol, rank, ← dim]
  push_cast
  field_simp
  ring

end PrimeFiltration
