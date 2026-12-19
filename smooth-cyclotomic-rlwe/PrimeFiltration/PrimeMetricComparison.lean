import PrimeFiltration.Periods
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PrimeFiltration

open NumberField Matrix
open scoped BigOperators ENNReal

/-- The upper squared-norm factor in the shifted power basis. -/
noncomputable def primeMetricDistortion (p : ℕ) : ℝ := (p : ℝ) ^ ((↑(p - 1) : ℝ)⁻¹)

/-- The rank-one correction in the prime-cyclotomic trace Gram matrix. -/
noncomputable def primeMetricCore (p : ℕ) : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ :=
  1 - Matrix.of (fun _ _ => (p : ℝ)⁻¹)

/-- The trace pairing is divided by the degree. The conjugate of a root
of unity in any complex embedding is its inverse. -/
noncomputable def primeNormalizedTraceGram {p : ℕ} [Fact p.Prime] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hz : IsPrimitiveRoot ζ p) : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ :=
  Matrix.of fun i j =>
    (Algebra.trace ℚ K ((shiftedIntegralBasis hz i : K) * (shiftedIntegralBasis hz j : K)⁻¹) : ℝ) /
      ↑(p - 1)

theorem primeNormalizedTraceGram_eq {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hz : IsPrimitiveRoot ζ p) :
    primeNormalizedTraceGram hz = ((p : ℝ) / ↑(p - 1)) • primeMetricCore p := by
  classical
  have p2 := hp.out.two_le
  have pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  let m := i.val + 1 + (p - (j.val + 1))
  have hmul : ζ ^ (p - (j.val + 1)) * ζ ^ (j.val + 1) = 1 := by
    rw [← pow_add, show p - (j.val + 1) + (j.val + 1) = p by omega, hz.pow_eq_one]
  have inv : (ζ ^ (j.val + 1))⁻¹ = ζ ^ (p - (j.val + 1)) := by
    exact inv_eq_of_mul_eq_one_right (by simpa only [mul_comm] using hmul)
  have same : p ∣ m ↔ i = j := by
    constructor
    · intro h
      have lower : p ≤ m := Nat.le_of_dvd (by dsimp [m]; omega) h
      have small : m - p < p := by dsimp [m] at *; omega
      have zero := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub h (dvd_refl p)) small
      exact Fin.ext (by dsimp [m] at *; omega)
    · rintro rfl
      exact (show m = p by dsimp [m]; omega) ▸ dvd_refl p
  simp only [primeNormalizedTraceGram, Matrix.of_apply, shiftedIntegralBasis_apply, inv, ← pow_add,
    primeMetricCore, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply]
  change (Algebra.trace ℚ K (ζ ^ m) : ℝ) / ↑(p - 1) =
    ((p : ℝ) / ↑(p - 1)) * ((if i = j then 1 else 0) - (p : ℝ)⁻¹)
  rw [primePowerTrace hz]
  simp only [same]
  split_ifs <;> push_cast <;> field_simp
  ring


theorem primeMetricCore_det {p : ℕ} (hp : 2 ≤ p) :
    (primeMetricCore p).det = (p : ℝ)⁻¹ := by
  classical
  let u : Fin (p - 1) → ℝ := fun _ => -(p : ℝ)⁻¹
  let v : Fin (p - 1) → ℝ := fun _ => 1
  have eq : primeMetricCore p = 1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    simp [primeMetricCore, Matrix.mul_apply, u, v, sub_eq_add_neg]
  rw [eq, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have p0 : (p : ℝ) ≠ 0 := by positivity
  simp only [dotProduct, u, v, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  field_simp
  ring

/-- The Gram matrix with the trace normalization rescaled to covolume one. -/
noncomputable def primeUnitCovolumeGram (p : ℕ) : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ :=
  primeMetricDistortion p • primeMetricCore p

theorem primeMetricDistortion_pos {p : ℕ} (hp : 2 ≤ p) : 0 < primeMetricDistortion p :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < p by omega)) _

theorem primeUnitCovolumeGram_det {p : ℕ} (hp : 2 ≤ p) :
    (primeUnitCovolumeGram p).det = 1 := by
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  rw [primeUnitCovolumeGram, Matrix.det_smul, Fintype.card_fin, primeMetricCore_det hp,
    primeMetricDistortion, Real.rpow_inv_natCast_pow (by positivity) (by omega), mul_inv_cancel₀ p0]

/-- Rescaling a Gram matrix by a scalar rescales squared norms by that scalar.
Here the original trace metric is the degree-normalized one. -/
theorem primeUnitCovolumeGram_rescale {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hz : IsPrimitiveRoot ζ p) :
    primeUnitCovolumeGram p = (primeMetricDistortion p * ↑(p - 1) / (p : ℝ)) • primeNormalizedTraceGram hz := by
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have n0 : (↑(p - 1) : ℝ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by have := hp.out.two_le; omega)
  rw [primeNormalizedTraceGram_eq hz, primeUnitCovolumeGram, smul_smul]
  congr 1
  field_simp

/-- Coefficient Euclidean squared norm. -/
def primeCoeffSq {p : ℕ} (x : Fin (p - 1) → ℝ) : ℝ := ∑ i, x i ^ 2

/-- Squared norm for the unit-covolume trace metric. -/
noncomputable def primeUnitMetricSq {p : ℕ} (x : Fin (p - 1) → ℝ) : ℝ :=
  x ⬝ᵥ (primeUnitCovolumeGram p *ᵥ x)

theorem primeUnitMetricSq_formula {p : ℕ} (x : Fin (p - 1) → ℝ) :
    primeUnitMetricSq x = primeMetricDistortion p *
      (primeCoeffSq x - (p : ℝ)⁻¹ * (∑ i, x i)^2) := by
  classical
  have core (i : Fin (p - 1)) :
      (primeMetricCore p *ᵥ x) i = x i - (p : ℝ)⁻¹ * ∑ j, x j := by
    rw [primeMetricCore, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum]
  have scaled (i : Fin (p - 1)) :
      (primeUnitCovolumeGram p *ᵥ x) i =
        primeMetricDistortion p * (x i - (p : ℝ)⁻¹ * ∑ j, x j) := by
    rw [primeUnitCovolumeGram, Matrix.smul_mulVec]
    exact congrArg (primeMetricDistortion p * ·) (core i)
  simp only [primeUnitMetricSq, dotProduct, scaled]
  calc
    _ = ∑ i, primeMetricDistortion p * (x i ^ 2 - x i * ((p : ℝ)⁻¹ * ∑ j, x j)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, primeCoeffSq]
      ring

theorem primeUnitMetricSq_le {p : ℕ} (x : Fin (p - 1) → ℝ) :
    primeUnitMetricSq x ≤ primeMetricDistortion p * primeCoeffSq x := by
  rw [primeUnitMetricSq_formula]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem primeUnitMetricSq_eq_iff {p : ℕ} (hp : 2 ≤ p) (x : Fin (p - 1) → ℝ) :
    primeUnitMetricSq x = primeMetricDistortion p * primeCoeffSq x ↔ (∑ i, x i) = 0 := by
  rw [primeUnitMetricSq_formula, mul_right_inj' (primeMetricDistortion_pos hp).ne']
  have p0 : ((p : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (show p ≠ 0 by omega))
  simp [sub_eq_self, mul_eq_zero, p0]

/-- An integer coefficient vector attains equality exactly when its signed
coefficient sum vanishes. -/
theorem primeUnitMetricSq_int_eq_iff {p : ℕ} (hp : 2 ≤ p) (x : Fin (p - 1) → ℤ) :
    primeUnitMetricSq (fun i => (x i : ℝ)) = primeMetricDistortion p * primeCoeffSq (fun i => (x i : ℝ)) ↔
      (∑ i, x i) = 0 := by
  rw [primeUnitMetricSq_eq_iff hp]
  exact_mod_cast (Iff.rfl : (∑ i, x i) = 0 ↔ (∑ i, x i) = 0)

/-- The factor is optimal already on nonzero integer coefficient vectors. -/
theorem primeMetricDistortion_sharp {p : ℕ} (hp : 2 < p) :
    IsLeast {D : ℝ | ∀ x : Fin (p - 1) → ℤ, primeUnitMetricSq (fun i => (x i : ℝ)) ≤
      D * primeCoeffSq (fun i => (x i : ℝ))} (primeMetricDistortion p) := by
  classical
  refine ⟨fun x => primeUnitMetricSq_le (fun i => (x i : ℝ)), ?_⟩
  intro D hD
  let a : Fin (p - 1) := ⟨0, by omega⟩
  let b : Fin (p - 1) := ⟨1, by omega⟩
  have ab : a ≠ b := by intro h; have e := congrArg Fin.val h; simp [a,b] at e
  let x : Fin (p - 1) → ℤ := fun i => (if i = a then 1 else 0) - (if i = b then 1 else 0)
  have zero : ∑ i, x i = 0 := by simp [x,Finset.sum_sub_distrib]
  have h := hD x
  rw [(primeUnitMetricSq_int_eq_iff (by omega) x).2 zero] at h
  apply le_of_mul_le_mul_right h
  apply Finset.sum_pos' (fun i _ => sq_nonneg _)
  exact ⟨a,Finset.mem_univ _,by simp [x,ab]⟩

end PrimeFiltration
