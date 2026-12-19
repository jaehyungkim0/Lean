import PrimeFiltration.PrimePowerConductor
import QL.LinAlg.Gram.Hadamard
import QL.Lattice.Hermitian.Euclid.Basic
import QL.NumberField.Place.Above

namespace PrimeFiltration

open QL NumberField Module Matrix

/-- The normalized covolume per real place is at most the square root of
the base prime, uniformly in the conductor exponent. -/
theorem primePowerIntegerCovol_le {p a : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (odd : 2 < p) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) [IsTotallyReal F] :
    intCovol F ≤ (Real.sqrt p)^(finrank ℚ F) := by
  obtain ⟨n, θ, cells, pres, _, ⟨D⟩⟩ := primePower_exists_realTracePresentation odd root F
  obtain ⟨B, hB⟩ := pres.2.1
  let X : Matrix (Place F) (Fin n) ℝ := Matrix.of fun v j => v (θ j)
  let G := Xᵀ * X
  let r : ℚ := p ^ D.precedingExponent
  let h : ℚ := D.relativeDegree
  have rp : 0 < r := by dsimp [r]; positivity
  have hpR : (0 : ℚ) < p := by positivity
  have hpos : 0 < h := by
    dsimp [h]
    exact_mod_cast (zero_lt_two.trans_le D.relativeDegree_two_le)
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have dim' : (n : ℚ) * h = r * (p - 1) := by
    have eq := congrArg (Nat.cast : ℕ → ℚ) D.degree_eq
    simpa [h, r, dim, Nat.cast_sub hp.out.one_lt.le] using eq
  have fn : (finrank ℚ F : ℚ) * h = r * (p - 1) := by simpa only [dim] using dim'
  have blk := primePowerGramBlock_zero_sum θ D.label {0} r p h rp hpR fn D.trace_eq D.gram_eq
  let b : ℚ := (Finset.univ.filter (fun i => D.label i = {0})).card
  have size : h * b = p - 1 := blk.1
  have bone : 1 ≤ b := by
    have pos : 0 < b := pos_of_mul_pos_right (size.symm ▸ sub_pos.mpr (show (1 : ℚ) < p by exact_mod_cast hp.out.one_lt)) hpos.le
    have cpos : 0 < (Finset.univ.filter (fun i => D.label i = {0})).card := by
      dsimp [b] at pos
      exact_mod_cast pos
    dsimp [b]
    exact_mod_cast (Nat.succ_le_iff.2 cpos)
  have dimB : (n : ℚ) = r * b := by
    apply mul_right_cancel₀ hpos.ne'
    rw [dim', mul_assoc, mul_comm b, size]
  have rn : (r : ℝ) ≤ (n : ℝ) := by
    have rel : r ≤ n := dimB ▸ le_mul_of_one_le_right rp.le bone
    exact_mod_cast rel
  have eq : G = (Algebra.traceMatrix ℚ θ).map (Rat.castHom ℝ) := by
    ext i j
    simp only [G, X, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.map_apply,
      Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    change _ = (Algebra.trace ℚ F (θ i * θ j) : ℝ)
    rw [QL.trace_eq_sum]
    simp only [map_mul]
  have psd : G.PosSemidef := by
    rw [show G = Xᴴ * X by rw [conjTranspose_eq_transpose_of_trivial]]
    exact posSemidef_conjTranspose_mul_self _
  have diag (i : Fin n) : G i i ≤ (p : ℝ) * n := by
    rw [eq]
    change (Algebra.trace ℚ F (θ i * θ i) : ℝ) ≤ _
    have diagQ : Algebra.trace ℚ F (θ i * θ i) ≤ r * p := by
      rw [D.gram_eq, ite_eq_left rfl, ite_eq_left rfl]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by split <;> positivity)) rp.le
    calc
      _ ≤ (r : ℝ) * p := by
        rw [← Rat.cast_natCast p, ← Rat.cast_mul]
        exact Rat.cast_le.mpr diagQ
      _ ≤ _ := by rw [mul_comm (r : ℝ)]; exact mul_le_mul_of_nonneg_left rn (by positivity)
  have eb : B.localizationLocalization ℚ (nonZeroDivisors ℤ) F = θ := by
    ext i
    exact congrArg Subtype.val ((Basis.localizationLocalization_apply ℚ
      (nonZeroDivisors ℤ) F B i).trans (hB i))
  have disc : G.det = (NumberField.discr F : ℝ) := by
    rw [eq]
    refine ((Rat.castHom ℝ).map_det (Algebra.traceMatrix ℚ θ)).symm.trans ?_
    change ((Algebra.traceMatrix ℚ θ).det : ℝ) = _
    rw [← Algebra.discr_def, ← eb, Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) F,
      NumberField.discr_eq_discr F B]
    simp
  have discr_le : |(NumberField.discr F : ℝ)| ≤ ((p : ℝ) * n)^n := by
    rw [← disc, abs_of_nonneg psd.det_nonneg]
    refine psd.det_le_prod_diag.trans ?_
    simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => psd.diag_nonneg (i := i)) (fun i _ => diag i)
  have np : (0 : ℝ) < n := by
    exact_mod_cast (dim ▸ (Module.finrank_pos : 0 < finrank ℚ F))
  unfold intCovol
  rw [dim, Real.sqrt_le_left (by positivity), ← pow_mul, Nat.mul_comm n 2, pow_mul,
    Real.sq_sqrt (Nat.cast_nonneg p)]
  exact (div_le_iff₀ (by positivity)).mpr (by rwa [← mul_pow])
  
end PrimeFiltration
