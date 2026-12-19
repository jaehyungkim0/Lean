import PrimeFiltration.PeriodRationalRoundingHeight
import PrimeFiltration.PeriodCodifferent

namespace PrimeFiltration.OneField
open QL Matrix Module NumberField

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodTraceGram_entry (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (i j : Fin r) (a b : Fin n) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    periodTraceGram T B (i,a) (j,b) = Algebra.trace ℚ F
      (θ a * θ b * θ.equivFun.symm (B i j)) := by
  have mulBasis : θ.equivFun.symm (fun t => periodMultiplicationTable p
      (fun i => (A i).image ZMod.val) t a b) = θ a * θ b := by
    apply θ.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext t
    exact periodMultiplicationTable_eq hz pres size t a b
  simp only [periodTraceGram, Matrix.of_apply]
  rw [periodRegular_eq hz pres size, ← Algebra.trace_eq_matrix_trace θ,
    decode_periodProduct hz pres size, mulBasis]

private theorem periodTraceGram_add_sub (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (B C : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    periodTraceGram T (B+C) = periodTraceGram T B + periodTraceGram T C ∧
      periodTraceGram T (B-C) = periodTraceGram T B - periodTraceGram T C := by
  constructor <;> apply Matrix.ext <;> rintro ⟨i,a⟩ ⟨j,b⟩
  · simp only [Matrix.add_apply, periodTraceGram_entry hz pres size, map_add, mul_add]
  · simp only [Matrix.sub_apply, periodTraceGram_entry hz pres size, map_sub, mul_sub]

set_option maxHeartbeats 700000 in
/-- The written trace Gram matrix determines each original coordinate by
a fixed linear combination from the written trace-dual basis. -/
theorem periodTraceGram_recover (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (i j : Fin r) (t : Fin n) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    B i j t = -∑ a, ∑ b, (periodSharpRows p n (writeCells A) t b / n) * periodTraceGram T B (i,a) (j,b) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let w := θ.equivFun.symm (B i j)
  let d := periodSharpRows p n (writeCells A) t
  have dim : 0 < n := by
    rw [← Fintype.card_fin n, ← Module.finrank_eq_card_basis θ]
    exact finrank_pos
  have unity : (∑ a, θ a) = -1 := by
    have h : θ.equivFun.symm (fun _ => (-1 : ℚ)) = 1 := decode_periodOne hz pres
    rw [Basis.equivFun_symm_apply] at h
    simp only [neg_smul, one_smul, Finset.sum_neg_distrib] at h
    exact neg_eq_iff_eq_neg.mp h
  have dual : θ.traceDual t = ∑ b, (d b / n : ℚ) • θ b := by
    have decoded := periodSharpRows_eq hz pres size t
    rw [Basis.equivFun_symm_apply] at decoded
    calc
      _ = ((n : ℚ)⁻¹ : ℚ) • ((n : ℚ) • θ.traceDual t) := (inv_smul_smul₀ (by positivity) _).symm
      _ = ((n : ℚ)⁻¹ : ℚ) • ∑ b, d b • θ b := by rw [← decoded]
      _ = _ := by simp [Finset.smul_sum, smul_smul, div_eq_mul_inv, mul_comm]
  have tr : B i j t = Algebra.trace ℚ F (w * θ.traceDual t) := by
    have repr := θ.traceDual.traceDual_repr_apply w t
    rw [θ.traceDual_traceDual] at repr
    change (θ.equivFun w) t = _ at repr
    simpa only [w, θ.equivFun.apply_symm_apply, Algebra.traceForm_apply] using repr
  have product (a : Fin n) : θ a * θ.traceDual t * w =
      ∑ b, (d b / n : ℚ) • (θ a * θ b * w) := by
    rw [dual, Finset.mul_sum, Finset.sum_mul]
    simp only [mul_smul_comm, smul_mul_assoc]
  change B i j t = -∑ a, ∑ b, (d b / n) * periodTraceGram T B (i,a) (j,b)
  have inner (a : Fin n) :
      (∑ b, (d b / n) * periodTraceGram T B (i,a) (j,b)) =
        Algebra.trace ℚ F (θ a * θ.traceDual t * w) := by
    rw [product, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have entry : periodTraceGram T B (i,a) (j,b) =
        Algebra.trace ℚ F (θ a * θ b * w) := periodTraceGram_entry hz pres size B i j a b
    rw [entry, map_smul]
    rfl
  rw [Finset.sum_congr rfl (fun a _ => inner a), ← map_sum, ← Finset.sum_mul, ← Finset.sum_mul,
    unity, neg_one_mul, neg_mul, map_neg, neg_neg, tr, mul_comm w]

/-- The exact written acceptance test bounds all of the written
coefficients of the tested lift using a fixed comparison trace. -/
theorem periodRoundingLift_coordinate_bound (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (B C : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (i j : Fin r) (t : Fin n) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    periodAbsLe T B C →
      |B i j t| ≤ (n : ℚ) * (∑ b, |periodSharpRows p n (writeCells A) t b / n|) *
        (2*(periodTraceGram T C).trace) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  change periodAbsLe T B C → |B i j t| ≤ (n : ℚ) *
    (∑ b, |periodSharpRows p n (writeCells A) t b / n|) * (2*(periodTraceGram T C).trace)
  intro pass
  have linear := periodTraceGram_add_sub hz pres size C B
  dsimp only at linear
  have l : (periodTraceGram T C - periodTraceGram T B).PosSemidef := linear.2 ▸ pass.1
  have h : (periodTraceGram T C + periodTraceGram T B).PosSemidef := linear.1 ▸ pass.2
  have bound (a b : Fin n) := abs_entry_le_trace_of_period_tests _ _ l h (i,a) (j,b)
  rw [show B i j t = -∑ a, ∑ b, (periodSharpRows p n (writeCells A) t b / n) *
      periodTraceGram T B (i,a) (j,b) from periodTraceGram_recover hz pres size B i j t, abs_neg]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _a : Fin n, ∑ b, |periodSharpRows p n (writeCells A) t b / n| *
        (2*(periodTraceGram T C).trace) := by
      refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs ..).trans ?_
      refine Finset.sum_le_sum fun b _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bound a b) (abs_nonneg _)
    _ = _ := by simp [← Finset.sum_mul, mul_assoc, nsmul_eq_mul]

end PrimeFiltration.OneField
