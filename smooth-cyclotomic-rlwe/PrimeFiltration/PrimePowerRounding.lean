import PrimeFiltration.PrimePowerTarget
import PrimeFiltration.PeriodReset

namespace PrimeFiltration

open QL Module NumberField Finset OneField

variable {m n : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K] {ζ : K}
    {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod m)}

/-- The row sum of the embedding matrix is at most the ambient conductor.
This estimate also applies when the cells were lifted from a lower level. -/
theorem primePower_periodRowBound (root : IsPrimitiveRoot ζ m)
    (pres : IsPrimePowerPeriodPresentation ζ F θ A) (v : Place F) :
    ∑ j, |v (θ j)| ≤ (m : ℝ) := by
  classical
  let _ : Algebra F ℂ := (Complex.ofRealHom.comp v).toAlgebra
  let σ : K →ₐ[F] ℂ := IsAlgClosed.lift
  have unit : ‖σ ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, root.pow_eq_one, map_one]) (NeZero.ne m)
  have bound (j : Fin n) : |v (θ j)| ≤ ((A j).card : ℝ) := by
    have ev : σ (θ j : K) = (v (θ j) : ℂ) := σ.commutes (θ j)
    calc
      |v (θ j)| = ‖σ (θ j : K)‖ := by simp [ev]
      _ = ‖∑ a ∈ A j, (σ ζ) ^ a.val‖ := by rw [pres.1 j]; simp [period]
      _ ≤ ∑ a ∈ A j, ‖(σ ζ) ^ a.val‖ := norm_sum_le ..
      _ = _ := by simp [norm_pow, unit]
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint A :=
    fun i _ j _ ne => pres.2.2 ne
  have card : ∑ j, (A j).card ≤ m := by
    rw [← card_biUnion dis]
    simpa using (univ.biUnion A).card_le_univ
  exact (sum_le_sum fun j _ => bound j).trans (by exact_mod_cast card)

/-- Rounding period coordinates at the dyadic mesh uses the same
entrywise error as at prime conductor. -/
theorem primePower_entryMeshError (root : IsPrimitiveRoot ζ m)
    (pres : IsPrimePowerPeriodPresentation ζ F θ A)
    (v : Place F) (Q : ℕ) (hQ : 0 < Q) (c : Fin n → ℚ) :
    |v (θ.equivFun.symm (roundedEntry Q c)) - v (θ.equivFun.symm c)| ≤ (m : ℝ)/(2*Q) := by
  have qp : (0 : ℝ) < Q := by exact_mod_cast hQ
  have eval (d : Fin n → ℚ) : v (θ.equivFun.symm d) = ∑ j, (d j : ℝ) * v (θ j) := by
    simp [Basis.equivFun_symm_apply, Algebra.smul_def]
  rw [eval, eval, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j, |(roundedEntry Q c j : ℝ) * v (θ j) - (c j : ℝ) * v (θ j)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ j, (1/(2*(Q : ℝ))) * |v (θ j)| := by
      apply sum_le_sum
      intro j _
      rw [← sub_mul, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have err := (show (|(gridNumerator Q (c j) : ℚ) - Q*c j| : ℝ) ≤ ((1/2 : ℚ) : ℝ) by
        exact_mod_cast gridNumerator_error Q (c j))
      push_cast at err
      simp only [roundedEntry, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      have id : (gridNumerator Q (c j) : ℝ)/Q - c j = (gridNumerator Q (c j)-Q*c j)/Q := by
        field_simp
      rw [id, abs_div, abs_of_pos qp, div_le_iff₀ qp]
      convert err using 1
      field_simp
    _ ≤ (1/(2*(Q : ℝ))) * m := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (primePower_periodRowBound root pres v) (by positivity)
    _ = _ := by ring


end PrimeFiltration
