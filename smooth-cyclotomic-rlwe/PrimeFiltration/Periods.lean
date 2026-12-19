import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic

/-! Trace calculations for periods in a prime cyclotomic field. The second factor
of the pairing uses the exponents `-b`, so the formulas also apply before passage
to a real subfield. -/

namespace PrimeFiltration

open Polynomial Finset NumberField

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K}

private theorem nextCoeff_prime_cyclotomic :
    (cyclotomic p ℚ).nextCoeff = 1 := by
  have degree : (cyclotomic p ℚ).natDegree = p - 1 := by
    rw [natDegree_cyclotomic, Nat.totient_prime hp.out]
  have two := hp.out.two_le
  rw [nextCoeff_of_natDegree_pos (by omega : 0 < (cyclotomic p ℚ).natDegree),
    degree, cyclotomic_prime, finsetSum_coeff]
  simp [coeff_X_pow, show p - 1 - 1 < p by omega]

theorem primePowerTrace (hz : IsPrimitiveRoot ζ p) (m : ℕ) :
    Algebra.trace ℚ K (ζ ^ m) = (if p ∣ m then (p : ℚ) else 0) - 1 := by
  classical
  split_ifs with hm
  · rw [(hz.pow_eq_one_iff_dvd m).mpr hm, ← map_one (algebraMap ℚ K),
      Algebra.trace_algebraMap, IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp.out]
    have pos := hp.out.pos
    simp [Nat.cast_sub (by omega : 1 ≤ p)]
  · have prim := hz.pow_of_coprime m (hp.out.coprime_iff_not_dvd.mpr hm).symm
    rw [← prim.powerBasis_gen ℚ, PowerBasis.trace_gen_eq_nextCoeff_minpoly,
      prim.powerBasis_gen ℚ, ← prim.minpoly_eq_cyclotomic_of_irreducible
        (cyclotomic.irreducible_rat hp.out.pos), nextCoeff_prime_cyclotomic]
    norm_num

/-- The integral basis indexed by exponents 1 through p-1, obtained from the
usual power basis by multiplication by the integral unit ζ. -/
noncomputable def shiftedIntegralBasis (hz : IsPrimitiveRoot ζ p) :
    Module.Basis (Fin (p - 1)) ℤ (𝓞 K) :=
  let u := hz.toInteger_isPrimitiveRoot.isUnit hp.out.ne_zero
  let b := hz.integralPowerBasis.basis.map ((Units.mulLeftLinearEquiv ℤ (𝓞 K)) u.unit)
  b.reindex (finCongr (hz.integralPowerBasis_dim.trans (Nat.totient_prime hp.out)))

theorem shiftedIntegralBasis_apply (hz : IsPrimitiveRoot ζ p) (i : Fin (p - 1)) :
    (shiftedIntegralBasis hz i : K) = ζ ^ (i.val + 1) := by
  simp [shiftedIntegralBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, pow_succ']
  rfl

/-- Sum of powers over a subset of residue classes. -/
noncomputable def period (ζ : K) (s : Finset (ZMod p)) : K := ∑ a ∈ s, ζ ^ a.val

/-- Sum with the exponents negated (complex conjugation in the standard embedding). -/
noncomputable def conjugatePeriod (ζ : K) (s : Finset (ZMod p)) : K := ∑ a ∈ s, ζ ^ (-a).val

theorem tracePeriodNonzeroExponents (hz : IsPrimitiveRoot ζ p) (s : Finset (ZMod p))
    (nonzero : 0 ∉ s) : Algebra.trace ℚ K (period ζ s) = -(s.card : ℚ) := by
  unfold period
  rw [map_sum]
  calc
    _ = ∑ _a ∈ s, (-1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro a ha
      have nd : ¬ p ∣ a.val := by
        rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
        rintro rfl
        exact nonzero ha
      simp [primePowerTrace hz, nd]
    _ = _ := by simp

/-- The trace pairing counts matching residues and subtracts the number of pairs. -/
theorem periodTrace (hz : IsPrimitiveRoot ζ p) (s t : Finset (ZMod p)) :
    Algebra.trace ℚ K (period ζ s * conjugatePeriod ζ t) =
      (p : ℚ) * (s ∩ t).card - (s.card : ℚ) * t.card := by
  classical
  have matchResidue (a b : ZMod p) : p ∣ a.val + (-b).val ↔ a = b := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact add_neg_eq_zero
  simp only [period, conjugatePeriod, Finset.sum_mul, Finset.mul_sum, map_sum,
    ← pow_add, primePowerTrace hz, matchResidue, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Finset.sum_filter]
  simp [Finset.filter_mem_eq_inter, inter_comm, mul_comm]

omit [NumberField K] [IsCyclotomicExtension {p} ℚ K] in
/-- Negation-stable exponent sets give the same period with negated exponents. -/
theorem conjugatePeriod_eq (ζ : K) (t : Finset (ZMod p))
    (stable : t.image (fun a => -a) = t) :
    conjugatePeriod ζ t = period ζ t := by
  classical
  unfold period conjugatePeriod
  conv_rhs => rw [← stable]
  rw [Finset.sum_image]
  intro a _ b _ eq
  simpa using eq

/-- Restrict the *ordinary* trace to a real period pair and divide by the
extension degree. The hypotheses name its exponent cells and their lifts into
the full cyclotomic field; the trace conclusion is computed, not assumed. -/
theorem realPeriodTrace (hz : IsPrimitiveRoot ζ p) (F : IntermediateField ℚ K)
    (s t : Finset (ZMod p)) (x y : F)
    (hx : (x : K) = period ζ s) (hy : (y : K) = period ζ t)
    (stable : t.image (fun a => -a) = t) (cells : s = t ∨ Disjoint s t)
    (hs : s.card = Module.finrank F K) (ht : t.card = Module.finrank F K) :
    Algebra.trace ℚ F (x * y) =
      (if s = t then (p : ℚ) else 0) - Module.finrank F K := by
  classical
  have pos : (0 : ℚ) < Module.finrank F K := by exact_mod_cast Module.finrank_pos
  apply mul_left_cancel₀ pos.ne'
  have restrictTrace : (Module.finrank F K : ℚ) * Algebra.trace ℚ F (x * y) =
      Algebra.trace ℚ K (algebraMap F K (x * y)) := by
    rw [← Algebra.trace_trace (S := F) (T := K), Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul]
  rw [restrictTrace, map_mul, IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply,
    hx, hy, ← conjugatePeriod_eq ζ t stable, periodTrace hz, hs, ht]
  rcases cells with eq | hd
  · subst t
    simp [hs]
    ring
  · have ne : s ≠ t := by
      intro e
      subst t
      have empty := Finset.disjoint_iff_inter_eq_empty.mp hd
      simp only [inter_self] at empty
      simp [empty] at hs
      exact (Nat.ne_of_gt Module.finrank_pos) hs.symm
    simp [ne, Finset.disjoint_iff_inter_eq_empty.mp hd]

end PrimeFiltration
