import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import QL.Lattice.Hermitian.Euclid.Basic

namespace PrimeFiltration

open Module NumberField

/-- The absolute discriminant of each subfield has root discriminant at most the conductor.
The integral form avoids taking a real root in subsequent height estimates. -/
theorem cyclotomic_subfield_discr_bound {m : ℕ} [NeZero m]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (F : IntermediateField ℚ K) :
    (discr F).natAbs ≤ m ^ finrank ℚ F := by
  have dvd : (discr F).natAbs ^ finrank F K ∣ (discr K).natAbs := by
    rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)]
    exact dvd_mul_left _ _
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) dvd
  apply (Nat.pow_le_pow_iff_left (show 0 < finrank F K from finrank_pos).ne').mp
  rw [← pow_mul, finrank_mul_finrank ℚ F K, IsCyclotomicExtension.Rat.finrank m K]
  apply le.trans
  rw [IsCyclotomicExtension.Rat.natAbs_discr m K]
  exact Nat.div_le_self _ _

set_option maxHeartbeats 1000000 in
open Polynomial in
/-- The conductor belongs to the absolute different of every intermediate field. -/
theorem cyclotomic_conductor_mem_subfield_different {m : ℕ} [NeZero m]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (F : IntermediateField ℚ K) :
    (m : 𝓞 F) ∈ differentIdeal ℤ (𝓞 F) := by
  let x := root.toInteger
  have power : x ^ m = 1 := Subtype.ext root.pow_eq_one
  have gen : Algebra.adjoin ℚ {algebraMap (𝓞 K) K x} = ⊤ := by
    change Algebra.adjoin ℚ {ζ} = ⊤
    simpa [root.powerBasis_gen ℚ] using (root.powerBasis ℚ).adjoin_gen_eq_top
  have deriv := aeval_derivative_mem_differentIdeal ℤ ℚ K x gen
  obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral (R := ℤ) x) (show aeval x (X ^ m - 1 : ℤ[X]) = 0 by simp [power])
  have eq := congrArg (fun f : ℤ[X] => aeval x (derivative f)) hq
  simp [derivative_X_pow, derivative_mul, minpoly.aeval] at eq
  have mem : (m : 𝓞 K) * x ^ (m - 1) ∈ differentIdeal ℤ (𝓞 K) := by
    rw [eq]
    exact Ideal.mul_mem_right _ _ deriv
  have up := (differentIdeal ℤ (𝓞 K)).mul_mem_right x mem
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (NeZero.pos m), power, mul_one,
    differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 F) (𝓞 K)] at up
  have down := Ideal.mul_le_right up
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 K) (differentIdeal ℤ (𝓞 F))]
  simpa [Ideal.mem_comap] using down

/-- Multiplication by the conductor clears the trace dual of the ring of integers,
including at wildly ramified primes. -/
theorem cyclotomic_clearIntermediateTraceDual {m : ℕ} [NeZero m]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (F : IntermediateField ℚ K) (x : F)
    (hx : ∀ y : F, IsIntegral ℤ y → IsIntegral ℤ (Algebra.trace ℚ F (x*y))) :
    IsIntegral ℤ ((m : F) * x) := by
  have h : (m : F) ∈ IsLocalization.coeSubmodule F (differentIdeal ℤ (𝓞 F)) :=
    ⟨m, cyclotomic_conductor_mem_subfield_different root F, map_natCast (algebraMap (𝓞 F) F) m⟩
  rw [coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem] at h
  have dual : x ∈ Submodule.traceDual ℤ ℚ (1 : Submodule (𝓞 F) F) := by
    apply Submodule.mem_traceDual.mpr
    intro y hy
    obtain ⟨z, rfl⟩ := Submodule.mem_one.mp hy
    exact IsIntegrallyClosed.isIntegral_iff.mp (hx _ z.2)
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp (h x dual)
  exact hz ▸ z.2

/-- The normalized logarithmic covolume lies within half a logarithm of the conductor
on either side of zero. -/
theorem cyclotomic_subfield_log_covol {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (F : IntermediateField ℚ K) :
    |Real.log (QL.intCovol F) / finrank ℚ F| ≤ Real.log m / 2 := by
  let n := finrank ℚ F
  have hn : (0 : ℝ) < n := by exact_mod_cast (finrank_pos : 0 < finrank ℚ F)
  have hm : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hd : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have disc1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast (Int.one_le_abs (discr_ne_zero F))
  have disc2 : |(discr F : ℝ)| ≤ (m : ℝ)^n := by
    have le := cyclotomic_subfield_discr_bound (K := K) (m := m) F
    exact_mod_cast (show |discr F| ≤ (m : ℤ)^n by
      rw [← Int.natCast_natAbs]; exact_mod_cast le)
  have nle : (n : ℝ) ≤ m := by
    have mult := finrank_mul_finrank ℚ F K
    rw [IsCyclotomicExtension.Rat.finrank m K] at mult
    exact_mod_cast (Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos m)) ⟨_, mult.symm⟩).trans
      (Nat.totient_le m)
  have ln := Real.log_le_log hn nle
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_of_lt (finrank_pos : 0 < finrank ℚ F))
  have ld := Real.log_le_log hd disc2
  rw [Real.log_pow] at ld
  change |Real.log (Real.sqrt (|(discr F : ℝ)| / (n : ℝ)^n)) / n| ≤ _
  rw [Real.log_sqrt (by positivity), Real.log_div hd.ne' (pow_pos hn _).ne', Real.log_pow,
    abs_le, le_div_iff₀ hn, div_le_iff₀ hn]
  constructor <;> nlinarith [Real.log_nonneg disc1, Real.log_nonneg n1,
    mul_nonneg hn.le (Real.log_nonneg n1), mul_le_mul_of_nonneg_left ln hn.le]

end PrimeFiltration
