import PrimeFiltration.SmoothTotientShortArithmetic
import QL.LinAlg.Det.Entries

namespace PrimeFiltration

open QL Matrix Module NumberField

/-- The determinant of the real embedding matrix of an integral basis has
absolute value at least one, independently of the ordering of the places. -/
theorem realEmbedding_det_ge_one {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (B : Basis (Fin n) ℤ (𝓞 F)) (places : Fin n ≃ Place F) :
    let V := of fun i j => places i (B j : F)
    (1 : ℝ) ≤ |V.det| := by
  intro V
  let c := B.localizationLocalization ℚ (nonZeroDivisors ℤ) F
  have gram : Vᵀ * V = (Algebra.traceMatrix ℚ c).map (Rat.castHom ℝ) := by
    ext i j
    change (∑ k, places k (B i : F) * places k (B j : F)) = (Algebra.trace ℚ F (c i*c j) : ℝ)
    rw [QL.trace_eq_sum]
    exact (places.sum_comp (fun w => w (B i : F) * w (B j : F))).trans
      (Finset.sum_congr rfl fun w _ => by rw [map_mul, show c i = (B i : F) from Basis.localizationLocalization_apply ..,
        show c j = (B j : F) from Basis.localizationLocalization_apply ..])
  have disc : V.det^2 = (NumberField.discr F : ℝ) := by
    have d := congrArg Matrix.det gram
    rw [det_mul, det_transpose] at d
    rw [pow_two, d]
    change ((Rat.castHom ℝ).mapMatrix (Algebra.traceMatrix ℚ c)).det = _
    rw [← RingHom.map_det]
    change ((Algebra.traceMatrix ℚ c).det : ℝ) = _
    rw [← Algebra.discr_def, Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) F,
      NumberField.discr_eq_discr F B]
    simp
  have lower : 1 ≤ |(NumberField.discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← disc, abs_pow] at lower
  nlinarith [abs_nonneg V.det]

/-- Explicit loss in converting embedding values back to basis coordinates.
Its bit length is O(n log(n M)) when the basis height is bounded by M. -/
theorem realEmbedding_inverse_bound {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (B : Basis (Fin n) ℤ (𝓞 F)) (places : Fin n ≃ Place F) {M : ℝ} (one : 1 ≤ M)
    (short : ∀ j i, |places i (B j : F)| ≤ M) (i j : Fin n) :
    let V := of fun k l => places k (B l : F)
    |V⁻¹ i j| ≤ (n*M)^n := by
  intro V
  have det := realEmbedding_det_ge_one B places
  change 1 ≤ |V.det| at det
  have inv : |V.det⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ det
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) inv).trans
    (by simpa only [Fintype.card_fin] using Matrix.abs_adjugate_le_pow (A := V) one (fun k l => short l k) i j)

/-- Rounding in embedding coordinates. Every real tuple has a vector on the
dyadic integral grid with the stated forward error and coefficient bound. -/
theorem realEmbedding_dyadic_round {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (B : Basis (Fin n) ℤ (𝓞 F)) (places : Fin n ≃ Place F) {M R : ℝ} (one : 1 ≤ M)
    (short : ∀ j i, |places i (B j : F)| ≤ M) (x : Fin n → ℝ) (bound : ∀ i, |x i| ≤ R) (p : ℕ) :
    let V := of fun k l => places k (B l : F)
    ∃ z : Fin n → ℤ, (∀ i, |(V *ᵥ fun j => (z j : ℝ)/(2:ℝ)^p) i - x i| ≤ n*M/(2:ℝ)^p) ∧
      ∀ j, |(z j : ℝ)| ≤ (2:ℝ)^p * n * (n*M)^n * R + 1 := by
  intro V
  let y := V⁻¹ *ᵥ x
  let q := (2 : ℝ)^p
  have pos : 0 < q := by positivity
  let z (j : Fin n) := ⌊q * y j⌋
  have err (j) : |(z j : ℝ) - q*y j| ≤ 1 := by
    have a := Int.floor_le (q * y j)
    have b := Int.lt_floor_add_one (q * y j)
    change |(⌊q*y j⌋ : ℝ) - q*y j| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have dist (j) : |(z j : ℝ)/q - y j| ≤ 1/q := by
    rw [div_sub', abs_div, abs_of_pos pos]
    exact div_le_div_of_nonneg_right (by simpa [mul_comm] using err j) pos.le
    exact pos.ne'
  have det := realEmbedding_det_ge_one B places
  change 1 ≤ |V.det| at det
  have unit : IsUnit V.det := isUnit_iff_ne_zero.mpr fun h => by simp [h] at det; linarith
  have back : V *ᵥ y = x := by rw [show y = _ from rfl, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
  refine ⟨z, fun i => ?_, fun j => ?_⟩
  · rw [← back]
    change |(∑ j, V i j * ((z j : ℝ)/q)) - ∑ j, V i j * y j| ≤ n*M/q
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _j : Fin n, M*(1/q) := Finset.sum_le_sum fun j _ => by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul (short j i) (dist j) (abs_nonneg _) (zero_le_one.trans one)
      _ = _ := by simp [div_eq_mul_inv, mul_assoc]
  · have mag : |y j| ≤ n * ((n*M)^n*R) := by
      change |∑ k, V⁻¹ j k * x k| ≤ _
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ ∑ _k : Fin n, (n*M)^n*R := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_mul (realEmbedding_inverse_bound B places one short j k) (bound k) (abs_nonneg _) (by positivity)
        _ = _ := by simp
    have tri := abs_add_le ((z j : ℝ)-q*y j) (q*y j)
    rw [sub_add_cancel, abs_mul, abs_of_pos pos] at tri
    calc
      _ ≤ 1 + q * (n*((n*M)^n*R)) := tri.trans (add_le_add (err _) (mul_le_mul_of_nonneg_left mag pos.le))
      _ = _ := by dsimp [q]; ring

end PrimeFiltration
