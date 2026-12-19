import PrimeFiltration.PeriodRoundingTraceHeight
import QL.LinAlg.Field.Pinv

namespace PrimeFiltration.OneField
open QL Matrix Module NumberField

/-- Regard the rational coefficients of the lift as a rectangular matrix. -/
def roundingLiftMatrix {r k : ℕ} (L : Fin k → Fin k → Fin r → ℚ) :
    Matrix (Fin k × Fin k) (Fin r) ℚ :=
  fun ab j => L ab.1 ab.2 j

/-- A left inverse of a written injective lift, computed over the rationals. -/
noncomputable def roundingLiftLeftInverse {r k : ℕ} (L : Fin k → Fin k → Fin r → ℚ) :
    Matrix (Fin r) (Fin k × Fin k) ℚ :=
  let M := roundingLiftMatrix L
  (Mᵀ*M)⁻¹ * Mᵀ

theorem roundingLiftLeftInverse_mul {r k : ℕ} (L : Fin k → Fin k → Fin r → ℚ)
    (hinj : Function.Injective (roundingLiftMatrix L).mulVec) :
    roundingLiftLeftInverse L * roundingLiftMatrix L = 1 := by
  let M := roundingLiftMatrix L
  change ((Mᵀ*M)⁻¹ * Mᵀ) * M = 1
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul]
  have H := PosDef.conjTranspose_mul_self M hinj
  rw [conjTranspose_eq_transpose_of_trivial] at H
  exact H.isUnit_det

/-- Injectivity of the intrinsic lift implies rational column
injectivity of its written coefficient matrix. -/
theorem roundingLiftMatrix_injective {F : Type} [Field F] [CharZero F] {r k : ℕ}
    (L : Fin k → Fin k → Fin r → ℚ) (lift : (Fin r → F) →ₗ[F] Matrix (Fin k) (Fin k) F)
    (formula : ∀ u a b, (lift u) a b = ∑ j, (L a b j : F) * u j)
    (hinj : Function.Injective lift) : Function.Injective (roundingLiftMatrix L).mulVec := by
  intro u v eq
  have maps : lift (fun j => (u j : F)) = lift (fun j => (v j : F)) := by
    apply Matrix.ext
    intro a b
    rw [formula, formula]
    have h := congrFun eq (a,b)
    change (∑ j, L a b j * u j) = ∑ j, L a b j * v j at h
    exact_mod_cast h
  funext j
  have h := congrFun (hinj maps) j
  exact_mod_cast h

variable {p n r k : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 550000 in
/-- Uniform bound on the coordinate error in any accepted answer. The
bound depends on the fixed comparison cap and the lift, so it applies
independently of the running center. -/
theorem periodRoundingAccept_error_bound (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (L : Fin k → Fin k → Fin r → ℚ) (hinj : Function.Injective (roundingLiftMatrix L).mulVec)
    (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ)) (c x : Fin r → Fin n → ℚ)
    (pass : periodRoundingAccept (periodMultiplicationTable p (fun i => (A i).image ZMod.val)) L cap c x)
    (j : Fin r) (t : Fin n) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let D : ℚ := (n : ℚ) * (∑ b, |periodSharpRows p n (writeCells A) t b / n|) *
      (2*(periodTraceGram T cap).trace)
    |x j t - c j t| ≤ (∑ q, |roundingLiftLeftInverse L j q|) * D := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D : ℚ := (n : ℚ) * (∑ b, |periodSharpRows p n (writeCells A) t b / n|) *
    (2*(periodTraceGram T cap).trace)
  let B := periodRoundingLift L (x-c)
  let R := roundingLiftLeftInverse L
  let v (j : Fin r) := x j t - c j t
  have proj : roundingLiftMatrix L *ᵥ v = fun q => B q.1 q.2 t := rfl
  have inv : R *ᵥ (fun q => B q.1 q.2 t) = v := by
    rw [← proj, mulVec_mulVec, roundingLiftLeftInverse_mul L hinj, one_mulVec]
  change |v j| ≤ _
  rw [← inv]
  change |∑ q, R j q * B q.1 q.2 t| ≤ _
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (periodRoundingLift_coordinate_bound hz pres size B cap q.1 q.2 t pass) (abs_nonneg _)

end PrimeFiltration.OneField
