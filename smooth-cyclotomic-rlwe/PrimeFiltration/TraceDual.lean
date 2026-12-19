import PrimeFiltration.Periods

/-! Clearing the absolute trace-dual denominator, first in the full prime
cyclotomic field and then in every intermediate field. -/

namespace PrimeFiltration

open NumberField Module

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K}

noncomputable def shiftedRationalBasis (hz : IsPrimitiveRoot ζ p) :
    Basis (Fin (p - 1)) ℚ K :=
  let u := hz.isUnit hp.out.ne_zero
  let b := (hz.powerBasis ℚ).basis.map ((Units.mulLeftLinearEquiv ℚ K) u.unit)
  b.reindex (finCongr ((hz.powerBasis ℚ).finrank.symm.trans
    ((IsCyclotomicExtension.Rat.finrank p K).trans (Nat.totient_prime hp.out))))

theorem shiftedRationalBasis_apply (hz : IsPrimitiveRoot ζ p) (i : Fin (p - 1)) :
    shiftedRationalBasis hz i = ζ ^ (i.val + 1) := by
  simp [shiftedRationalBasis, Basis.reindex_apply, PowerBasis.basis_eq_pow, pow_succ']

private theorem matchingPowers (i j : Fin (p - 1)) :
    p ∣ i.val + 1 + (p - (j.val + 1)) ↔ i = j := by
  have pos := hp.out.two_le
  have hi : i.val + 1 < p := by omega
  have hj : j.val + 1 < p := by omega
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hj.le,
    ZMod.natCast_self, zero_sub, add_neg_eq_zero]
  constructor
  · intro eq
    have e := congrArg ZMod.val eq
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e
    exact Fin.ext (by omega)
  · rintro rfl
    rfl

/-- The trace against this explicit integral element returns p times one
coordinate in the shifted power basis. -/
private theorem traceCoordinate (hz : IsPrimitiveRoot ζ p) (j : Fin (p - 1)) :
    Algebra.traceForm ℚ K (ζ ^ (p - (j.val + 1)) - 1) =
      (p : ℚ) • (shiftedRationalBasis hz).coord j := by
  classical
  apply (shiftedRationalBasis hz).ext
  intro i
  have hi : i.val + 1 < p := by have := i.isLt; omega
  have nonzero := Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_succ i.val) hi
  change Algebra.trace ℚ K ((ζ ^ (p - (j.val + 1)) - 1) * (shiftedRationalBasis hz i)) =
    (p : ℚ) * (shiftedRationalBasis hz).repr (shiftedRationalBasis hz i) j
  rw [Basis.repr_self, Finsupp.single_apply, shiftedRationalBasis_apply, sub_mul, one_mul, map_sub,
    ← pow_add, Nat.add_comm (p - (j.val + 1)), primePowerTrace hz, primePowerTrace hz]
  simp only [matchingPowers, nonzero, ↓reduceIte]
  split_ifs <;> ring

/-- If x pairs integrally with all algebraic integers then p*x is integral. -/
theorem clearTraceDual (hz : IsPrimitiveRoot ζ p) (x : K)
    (hx : ∀ y : K, IsIntegral ℤ y → IsIntegral ℤ (Algebra.trace ℚ K (x*y))) :
    IsIntegral ℤ ((p : K) * x) := by
  classical
  let b := shiftedRationalBasis hz
  have expand : (p : K) * x = ∑ i, ((p : ℚ) * b.repr x i) • b i := by
    simp_rw [← smul_smul, ← Finset.smul_sum, Basis.sum_repr, Algebra.smul_def, map_natCast]
  rw [expand]
  apply IsIntegral.sum
  intro i _
  have coord := congrArg (fun f : K →ₗ[ℚ] ℚ => f x) (traceCoordinate hz i)
  have yint := ((hz.isIntegral hp.out.pos).pow (p - (i.val + 1))).sub (isIntegral_one : IsIntegral ℤ (1 : K))
  have tint := hx (ζ ^ (p - (i.val + 1)) - 1) yint
  simp only [LinearMap.smul_apply, Basis.coord_apply, smul_eq_mul, Algebra.traceForm_apply] at coord
  rw [Algebra.smul_def, ← coord, mul_comm _ x]
  exact (tint.algebraMap (B := K)).mul (shiftedRationalBasis_apply hz i ▸ (hz.isIntegral hp.out.pos).pow _)

/-- The same denominator bound descends to every intermediate field by trace
transitivity and integrality of relative traces. No realness assumption occurs. -/
theorem clearIntermediateTraceDual (hz : IsPrimitiveRoot ζ p) (F : IntermediateField ℚ K) (x : F)
    (hx : ∀ y : F, IsIntegral ℤ y → IsIntegral ℤ (Algebra.trace ℚ F (x*y))) :
    IsIntegral ℤ ((p : F) * x) := by
  apply (isIntegral_algebraMap_iff (B := K)).mp
  rw [map_mul, map_natCast]
  apply clearTraceDual hz
  intro y hy
  rw [← Algebra.trace_trace (S := F) (T := K), ← Algebra.smul_def, map_smul, smul_eq_mul]
  exact hx _ (Algebra.isIntegral_trace hy)

/-- For any rational basis realized by disjoint real exponent cells of the
right size, the ordinary trace dual is explicit, entry by entry. -/
theorem realPeriodDual (hz : IsPrimitiveRoot ζ p) (F : IntermediateField ℚ K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ F) (A : ι → Finset (ZMod p))
    (lift : ∀ i, (b i : K) = period ζ (A i)) (avoid : ∀ i, 0 ∉ A i)
    (stable : ∀ i, (A i).image (fun a => -a) = A i)
    (apart : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (size : ∀ i, (A i).card = Module.finrank F K) (i : ι) :
    (p : F) * b.traceDual i = b i - Module.finrank F K := by
  classical
  have tr (j : ι) : Algebra.trace ℚ F (b j) = -1 := by
    have whole := tracePeriodNonzeroExponents hz (A j) (avoid j)
    rw [← lift, ← IntermediateField.algebraMap_apply, ← Algebra.trace_trace (S := F) (T := K),
      Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul, size] at whole
    have pos : (0 : ℚ) < Module.finrank F K := by exact_mod_cast Module.finrank_pos
    nlinarith
  have hdual : (b.traceDual : ι → F) =
      fun j => (p : ℚ)⁻¹ • (b j - (Module.finrank F K : F)) := by
    apply b.traceDual_eq_iff.mpr
    intro j k
    have pair := realPeriodTrace hz F (A j) (A k) (b j) (b k) (lift j) (lift k) (stable k)
      (by by_cases e : j = k
          · exact Or.inl (congrArg A e)
          · exact Or.inr (apart j k e)) (size j) (size k)
    have same : A j = A k ↔ j = k := by
      refine ⟨fun h => ?_, congrArg A⟩
      by_contra ne
      have empty := Finset.disjoint_iff_inter_eq_empty.mp (apart j k ne)
      rw [h, Finset.inter_self] at empty
      have pos := (size k) ▸ (Module.finrank_pos (R := F) (M := K))
      simp [empty] at pos
    simp only [same] at pair
    rw [Algebra.traceForm_apply, smul_mul_assoc, map_smul, sub_mul, map_sub, pair,
      ← nsmul_eq_mul, map_nsmul, tr]
    by_cases eq : j = k <;> simp [eq, Ne.symm, nsmul_eq_mul, hp.out.ne_zero]
  have val := congrFun hdual i
  rw [val, Algebra.smul_def, map_inv₀, map_natCast]
  have positive : (p : F) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  field_simp

/-- The normalized trace dual used for the integral-lattice sampler. -/
def InNormalizedTraceDual (F : Type*) [Field F] [NumberField F] (x : F) : Prop :=
  ∀ y : F, IsIntegral ℤ y →
    IsIntegral ℤ (Algebra.trace ℚ F (x*y) / Module.finrank ℚ F)

theorem normalizedDualGramIntegral (hz : IsPrimitiveRoot ζ p)
    (F : IntermediateField ℚ K) {x y : F}
    (hx : InNormalizedTraceDual F x) (hy : InNormalizedTraceDual F y) :
    IsIntegral ℤ ((p : ℚ) * (Algebra.trace ℚ F (x*y) / Module.finrank ℚ F)) := by
  have dimpos : (Module.finrank ℚ F : ℚ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have px := clearIntermediateTraceDual hz F x fun z hz' => by
    have int := (isIntegral_natCast (R := ℤ) (B := ℚ) (Module.finrank ℚ F)).mul (hx z hz')
    convert int using 1
    field_simp
  have tr := hy ((p : F)*x) px
  rw [show y * ((p : F)*x) = p • (x*y) by simp [nsmul_eq_mul]; ring,
    map_nsmul, nsmul_eq_mul, mul_div_assoc] at tr
  exact tr

end PrimeFiltration
