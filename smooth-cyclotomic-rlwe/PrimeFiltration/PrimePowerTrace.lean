import PrimeFiltration.PrimePowerCoordinates
import PrimeFiltration.Periods

namespace PrimeFiltration

open Module NumberField Polynomial

variable {p a : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] {ζ : K}

private theorem cyclotomic_prime_pow_nextCoeff (a : ℕ) :
    (cyclotomic (p ^ (a + 1)) ℚ).nextCoeff = if a = 0 then 1 else 0 := by
  classical
  by_cases h : a = 0
  · subst a
    have deg : (cyclotomic p ℚ).natDegree = p - 1 := by
      rw [natDegree_cyclotomic, Nat.totient_prime hp.out]
    have p2 := hp.out.two_le
    rw [ite_eq_left rfl, zero_add, pow_one,
      nextCoeff_of_natDegree_pos (by omega : 0 < (cyclotomic p ℚ).natDegree),
      deg, cyclotomic_prime, finsetSum_coeff]
    simp [coeff_X_pow, show p - 1 - 1 < p by omega]
  · have deg : (cyclotomic (p ^ (a + 1)) ℚ).natDegree = p ^ a * (p - 1) := by
      rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out]
    have pa : 1 < p ^ a := one_lt_pow₀ hp.out.one_lt h
    have pos : 0 < (cyclotomic (p ^ (a + 1)) ℚ).natDegree := by
      rw [deg]
      exact Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hp.out.one_lt)
    rw [ite_eq_right h, nextCoeff_of_natDegree_pos pos, deg,
      cyclotomic_prime_pow_eq_geom_sum hp.out, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    rw [← pow_mul, coeff_X_pow, ite_eq_right]
    intro eq
    have dvd : p ^ a ∣ p ^ a * (p - 1) - 1 := ⟨j, eq⟩
    have hd : p ^ a ∣ 1 :=
      (Nat.dvd_sub_iff_right (by omega : 1 ≤ p ^ a * (p - 1)) (dvd_mul_right _ _)).1 dvd
    exact (not_le_of_gt pa) (Nat.le_of_dvd Nat.one_pos hd)

/-- The ordinary trace of a cyclotomic power, in Ramanujan-sum form.
The two moduli refer to consecutive levels at the same prime. -/
theorem primePower_trace_pow (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (v : ℕ) :
    Algebra.trace ℚ K (ζ ^ v) =
      (if p ^ (a + 1) ∣ v then (p ^ (a + 1) : ℚ) else 0) -
      (if p ^ a ∣ v then (p ^ a : ℚ) else 0) := by
  classical
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  by_cases all : p ^ (a + 1) ∣ v
  · have prev := (Nat.pow_dvd_pow p (Nat.le_succ a)).trans all
    rw [ite_eq_left all, ite_eq_left prev, (root.pow_eq_one_iff_dvd v).2 all,
      ← map_one (algebraMap ℚ K), Algebra.trace_algebraMap,
      IsCyclotomicExtension.Rat.finrank (p ^ (a + 1)) K, Nat.totient_prime_pow_succ hp.out]
    simp [Nat.cast_sub (Nat.one_le_of_lt hp.out.one_lt), pow_succ]
    ring
  · rw [ite_eq_right all]
    let x := ζ ^ v
    have ord : orderOf x ∣ p ^ (a + 1) := orderOf_dvd_of_pow_eq_one (by
      dsimp [x]
      rw [← pow_mul, Nat.mul_comm, pow_mul, root.pow_eq_one, one_pow])
    obtain ⟨j, hj, eq⟩ := (Nat.dvd_prime_pow hp.out).1 ord
    have j0 : j ≠ 0 := by
      intro h
      apply all
      apply (root.pow_eq_one_iff_dvd v).1
      have key := pow_orderOf_eq_one x
      rw [eq, h, pow_zero, pow_one] at key
      exact key
    have primitive : IsPrimitiveRoot x (p ^ j) := eq ▸ IsPrimitiveRoot.orderOf x
    let : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    have prev : p ^ a ∣ v ↔ j = 1 := by
      calc
        p ^ a ∣ v ↔ p ^ (a + 1) ∣ v * p := by
          rw [pow_succ, Nat.mul_dvd_mul_iff_right hp.out.pos]
        _ ↔ x ^ p = 1 := by rw [← root.pow_eq_one_iff_dvd, pow_mul]
        _ ↔ p ^ j ∣ p := primitive.pow_eq_one_iff_dvd p
        _ ↔ j = 1 := by
          conv_lhs => arg 2; rw [← pow_one p]
          rw [Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]
          omega
    have tr := trace_eq_finrank_mul_minpoly_nextCoeff ℚ x
    rw [← primitive.minpoly_eq_cyclotomic_of_irreducible
      (cyclotomic.irreducible_rat (NeZero.pos (p ^ j)))] at tr
    change Algebra.trace ℚ K x = _
    rw [tr]
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0
    rw [cyclotomic_prime_pow_nextCoeff]
    by_cases b0 : b = 0
    · subst b
      rw [ite_eq_left rfl, ite_eq_left (prev.2 rfl)]
      let L := IntermediateField.adjoin ℚ ({x} : Set K)
      let : IsCyclotomicExtension {p ^ (0 + 1)} ℚ L :=
        primitive.intermediateField_adjoin_isCyclotomicExtension ℚ
      have lower : finrank ℚ L = p - 1 := by
        rw [IsCyclotomicExtension.Rat.finrank (p ^ (0 + 1)) L,
          Nat.totient_prime_pow_succ hp.out, pow_zero, one_mul]
      have tower := finrank_mul_finrank ℚ L K
      rw [lower, IsCyclotomicExtension.Rat.finrank (p ^ (a + 1)) K,
        Nat.totient_prime_pow_succ hp.out, Nat.mul_comm (p ^ a)] at tower
      have relative : finrank L K = p ^ a :=
        Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.out.one_lt) tower
      change (finrank L K : ℚ) * -1 = 0 - _
      rw [relative]
      push_cast
      ring
    · rw [ite_eq_right b0, ite_eq_right (fun h => b0 (by omega : b = 0))]
      simp

/-- The full-field pairing of two period cells counts coincidences modulo
the current conductor and modulo the preceding prime-power level. -/
theorem primePowerTrace_cells (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (s t : Finset (ZMod (p ^ (a + 1)))) :
    let red := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
    Algebra.trace ℚ K (period ζ s * (∑ y ∈ t, ζ ^ (-y).val)) = ∑ x ∈ s, ∑ y ∈ t,
      ((if x = y then (p ^ (a + 1) : ℚ) else 0) -
        (if red x = red y then (p ^ a : ℚ) else 0)) := by
  classical
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let red := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
  have large (x y : ZMod (p ^ (a + 1))) :
      p ^ (a + 1) ∣ x.val + (-y).val ↔ x = y := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact add_neg_eq_zero
  have small (x y : ZMod (p ^ (a + 1))) :
      p ^ a ∣ x.val + (-y).val ↔ red x = red y := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    have mapval (z : ZMod (p ^ (a + 1))) : (z.val : ZMod (p ^ a)) = red z := by
      conv_rhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    rw [mapval, mapval, map_neg, add_neg_eq_zero]
  change _ = ∑ x ∈ s, ∑ y ∈ t, _
  simp only [period, Finset.sum_mul, Finset.mul_sum, map_sum,
    ← pow_add, primePower_trace_pow root, large, small]
  exact Finset.sum_comm

/-- The ordinary subfield trace of a product of real periods. The divisor
is the full-field relative degree, so the result uses the same
normalization as the filtration metric. -/
theorem primePowerTrace_realCells (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) (s t : Finset (ZMod (p ^ (a + 1)))) (x y : F)
    (hx : (x : K) = period ζ s)
    (hy : (y : K) = ∑ z ∈ t, ζ ^ (-z).val) :
    let red := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
    (finrank F K : ℚ) * Algebra.trace ℚ F (x * y) = ∑ i ∈ s, ∑ j ∈ t,
      ((if i = j then (p ^ (a + 1) : ℚ) else 0) -
        (if red i = red j then (p ^ a : ℚ) else 0)) := by
  have eq : (finrank F K : ℚ) * Algebra.trace ℚ F (x * y) =
      Algebra.trace ℚ K (algebraMap F K (x * y)) := by
    rw [← Algebra.trace_trace (S := F) (T := K), Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul]
  rw [eq, map_mul, IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply, hx, hy]
  exact primePowerTrace_cells root s t

omit [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] in
/-- Over a totally real subfield the conjugate sum of inverse powers
represents the same period. -/
theorem primePower_real_period_inverse
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    [IsTotallyReal F] (s : Finset (ZMod (p ^ (a + 1)))) (x : F)
    (hx : (x : K) = period ζ s) :
    (x : K) = ∑ j ∈ s, ζ ^ (-j).val := by
  let m := p ^ (a + 1)
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let w := ι.toRingHom.comp F.val.toRingHom
  have real : ComplexEmbedding.IsReal w := InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  have hstar : star (ι (x : K)) = ι (x : K) := by
    change star (w x) = w x
    rw [← real.coe_embedding_apply x]
    exact Complex.conj_ofReal _
  have hn : ‖ι ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (n := m) (by rw [← map_pow, root.pow_eq_one, map_one])
      (NeZero.ne m)
  apply ι.injective
  change ι (x : K) = ι (∑ j ∈ s, ζ ^ (-j).val)
  rw [← hstar, hx, period, map_sum, map_sum, star_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_pow, map_pow, star_pow]
  change (starRingEnd ℂ (ι ζ)) ^ j.val = _
  rw [← Complex.inv_eq_conj hn, inv_pow]
  have hd : m ∣ j.val + (-j).val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, add_neg_cancel]
  have hpow : (ι ζ) ^ j.val * (ι ζ) ^ (-j).val = 1 := by
    rw [← pow_add, ← map_pow, (root.pow_eq_one_iff_dvd _).2 hd, map_one]
  exact inv_eq_of_mul_eq_one_right hpow

/-- The coincidence formula for a pair of periods in a totally real field. -/
theorem primePowerTrace_periodPair (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) [IsTotallyReal F]
    {n : ℕ} (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1))))
    (present : ∀ i, (θ i : K) = period ζ (cells i)) (i j : Fin n) :
    let red := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
    (finrank F K : ℚ) * Algebra.trace ℚ F (θ i * θ j) =
      ∑ x ∈ cells i, ∑ y ∈ cells j,
        ((if x = y then (p ^ (a + 1) : ℚ) else 0) -
          (if red x = red y then (p ^ a : ℚ) else 0)) :=
  primePowerTrace_realCells root F (cells i) (cells j) (θ i) (θ j) (present i)
    (primePower_real_period_inverse root F (cells j) (θ j) (present j))

end PrimeFiltration
