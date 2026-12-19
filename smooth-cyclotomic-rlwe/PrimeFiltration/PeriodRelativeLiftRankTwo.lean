import PrimeFiltration.PeriodRelativeLiftCongruence
import PrimeFiltration.PeriodRelativeLiftIntegral
import PrimeFiltration.PeriodRelativeLiftQuality

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField
open scoped MatrixOrder Classical

/-- The low branch produces an integral rank-two form whose lower scale is
uniform, with the stated upper scale from the child approximation. -/
theorem periodRelativeLift_rankTwo
    {F L J κ : Type} [Field F] [Field L] [NumberField F] [NumberField L]
    [IsTotallyReal L] [Algebra F L] [Fintype J] [Fintype κ] [DecidableEq κ]
    (β : Basis J F (Fin 2 → L)) (b : Basis κ ℚ L) (p : ℕ) (hp : 0 < p)
    (G : Matrix (Fin 2) (Fin 2) L) (Gpos : TotPos G) (Gdet : G.det = 1)
    (H : Matrix J J F) {s : ℝ} (hs : 0 < s)
    (basisIntegral : ∀ a, IsIntegral ℤ (b a))
    (dualIntegral : ∀ a, IsIntegral ℤ ((p : L) * b.traceDual a))
    (integral : ∀ x y : Fin 2 → L, (∀ i, IsIntegral ℤ (x i)) → (∀ i, IsIntegral ℤ (y i)) →
      IsIntegral ℤ (β.equivFun x ⬝ᵥ H *ᵥ β.equivFun y))
    (lo : ∀ v : Place F, (3 / 10 * s) • (periodRelativeTraceGram β G).map v ≤ H.map v)
    (hi : ∀ v : Place F, H.map v ≤ s • (periodRelativeTraceGram β G).map v) :
    let H₂ := (2 : L) • periodRelativeLiftForm β b p H
    let u := s * ((p : ℝ)^2 / (finrank F L : ℝ))
    (∀ i j, IsIntegral ℤ (H₂ i j)) ∧ 1 ≤ u ∧
      ∀ v : Place L, (1 / 3 : ℝ) • G.map v ≤ H₂.map v ∧ H₂.map v ≤ (2 * u) • G.map v := by
  intro H₂ u
  let D := periodRelativeLiftForm β b p H
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  have upos : 0 < u := by
    dsimp [u]
    exact mul_pos hs (div_pos (pow_pos (Nat.cast_pos.2 hp) _) (Nat.cast_pos.2 finrank_pos))
  have comp (v : Place L) :
      (3 / 10 * u) • G.map v ≤ D.map v ∧ D.map v ≤ u • G.map v := by
    simpa only [u, D, mul_assoc] using
      periodRelativeLiftForm_order β b p G H v (lo (v.below F)) (hi (v.below F))
  have Dint := periodRelativeLiftForm_integral β b p H basisIntegral dualIntegral integral
  have Dpos : TotPos D := fun v => ((Gpos v).smul (by positivity)).of_le (comp v).1
  have uone := periodLiftScale_one_le G D Gdet Dpos Dint upos (fun v => (comp v).2)
  refine ⟨fun i j => ?_, uone, fun v => ?_⟩
  · change IsIntegral ℤ ((2 : L) * D i j)
    have two : IsIntegral ℤ (2 : L) := by simpa only [one_add_one_eq_two] using
      (isIntegral_one : IsIntegral ℤ (1 : L)).add isIntegral_one
    exact two.mul (Dint i j)
  · have hh : H₂.map v = (2 : ℝ) • D.map v := by
      ext i j
      change v ((2 : L) * D i j) = (2 : ℝ) * v (D i j)
      rw [map_mul, map_ofNat]
    rw [hh]
    constructor
    · have coeff : (1 / 3 : ℝ) ≤ 2 * (3 / 10 * u) := by linarith
      have coeffMatrix : (1 / 3 : ℝ) • G.map v ≤ (2 * (3 / 10 * u)) • G.map v := by
        rw [Matrix.le_iff, ← sub_smul]
        exact (Gpos v).posSemidef.smul (sub_nonneg.2 coeff)
      exact coeffMatrix.trans (by
        rw [← smul_smul]
        exact smul_le_smul_of_nonneg_left (comp v).1 zero_le_two)
    · rw [← smul_smul]
      exact smul_le_smul_of_nonneg_left (comp v).2 zero_le_two

end PrimeFiltration.OneField
