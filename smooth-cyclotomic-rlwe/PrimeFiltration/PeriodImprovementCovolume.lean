import PrimeFiltration.PeriodShiftedMassField
import QL.LinAlg.Gram.Hadamard
import QL.Lattice.Hermitian.Euclid.Basic

namespace PrimeFiltration.OneField

open QL Matrix NumberField Module

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]

/-- The covolume per real embedding is bounded by `√p`, using the
diagonal of the exact integral period Gram matrix. -/
theorem periodIntegerCovol_le (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K) :
    intCovol E ≤ (Real.sqrt p)^(finrank ℚ E) := by
  classical
  let X : Matrix (Place E) (Fin n) ℝ := Matrix.of fun v j => v (θ j)
  let G := Xᵀ*X
  have eq : G = (Algebra.traceMatrix ℚ θ).map (Rat.castHom ℝ) := by
    apply Matrix.ext
    intro i j
    simp only [G, X, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.map_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    change _ = (Algebra.trace ℚ E (θ i*θ j) : ℝ)
    rw [QL.trace_eq_sum]
    simp only [map_mul]
  have pos : G.PosSemidef := by
    rw [show G = Xᴴ*X by rw [conjTranspose_eq_transpose_of_trivial]]
    exact posSemidef_conjTranspose_mul_self _
  have diag (i : Fin n) : G i i ≤ p := by
    rw [eq]
    change (Algebra.trace ℚ E (θ i*θ i) : ℝ) ≤ p
    rw [← Rat.cast_natCast (α := ℝ)]
    apply Rat.cast_le.2
    simp only [periodTracePair_eq hz pres size, ite_true]
    exact sub_le_self _ (Nat.cast_nonneg _)
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have det : G.det = (NumberField.discr E : ℝ) := by
    obtain ⟨b, hb⟩ := (periodIntegerBasis_isIdealBasis hz pres).exists_basis_coe
    let o := finBasisOfFinrankEq ℤ (𝓞 E) ((RingOfIntegers.rank E).trans dim)
    have ds := NumberFields.discr_idealBasis o b
    rw [hb] at ds
    have rat : Algebra.discr ℚ θ = (NumberField.discr E : ℚ) := by simpa using ds
    rw [eq]
    refine ((Rat.castHom ℝ).map_det (Algebra.traceMatrix ℚ θ)).symm.trans ?_
    change ((Algebra.traceMatrix ℚ θ).det : ℝ) = _
    rw [← Algebra.discr_def, rat, Rat.cast_intCast]
  have discr : |(NumberField.discr E : ℝ)| ≤ (p : ℝ)^n := by
    rw [← det, abs_of_nonneg pos.det_nonneg]
    refine pos.det_le_prod_diag.trans ?_
    have b := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => pos.diag_nonneg (i := i)) (fun i _ => diag i)
    simpa using b
  have oneN : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_iff.2 (dim ▸ finrank_pos))
  unfold intCovol
  rw [dim, Real.sqrt_le_left (by positivity)]
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
  exact ((div_le_self (abs_nonneg _) (one_le_pow₀ oneN))).trans discr

end PrimeFiltration.OneField
