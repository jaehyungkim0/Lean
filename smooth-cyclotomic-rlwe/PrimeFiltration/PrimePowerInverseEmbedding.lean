import PrimeFiltration.PrimePowerTrace
import PrimeFiltration.PrimePowerTarget

namespace PrimeFiltration

open Module NumberField

variable {p a : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] {ζ : K}

/-- Subtract the traces against two inverse powers in the same fiber.
The common fiber sum cancels even when the full power expansion is
redundant. -/
theorem primePower_trace_contrast (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (c : ZMod (p ^ (a + 1)) → ℚ) (x y : ZMod (p ^ (a + 1)))
    (same : ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) x =
      ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) y) :
    let z := ∑ j, c j • ζ ^ j.val
    Algebra.trace ℚ K (z * ζ ^ (-x).val) - Algebra.trace ℚ K (z * ζ ^ (-y).val) =
      ((p ^ (a + 1) : ℕ) : ℚ) * (c x - c y) := by
  classical
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let f := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
  have large (u v : ZMod (p ^ (a + 1))) :
      p ^ (a + 1) ∣ u.val + (-v).val ↔ u = v := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact add_neg_eq_zero
  have small (u v : ZMod (p ^ (a + 1))) : p ^ a ∣ u.val + (-v).val ↔ f u = f v := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    have mapval (w : ZMod (p ^ (a + 1))) : (w.val : ZMod (p ^ a)) = f w := by
      conv_rhs => rw [← ZMod.natCast_zmod_val w, map_natCast]
    rw [mapval, mapval, map_neg, add_neg_eq_zero]
  intro z
  dsimp only [z]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, ← pow_add,
    primePower_trace_pow root, large, small, smul_eq_mul]
  change f x = f y at same
  change
    (∑ j, c j * ((if j = x then (p ^ (a + 1) : ℚ) else 0) -
      (if f j = f x then (p ^ a : ℚ) else 0))) -
    (∑ j, c j * ((if j = y then (p ^ (a + 1) : ℚ) else 0) -
      (if f j = f y then (p ^ a : ℚ) else 0))) = _
  rw [same]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Nat.cast_pow]
  ring

omit [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] in
private theorem abs_trace_primePower_mul_pow_le (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (z : K) (t : ℕ) {M : ℝ} (bound : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ z‖ ≤ M) :
    |(Algebra.trace ℚ K (z * ζ ^ t) : ℝ)| ≤ finrank ℚ K * M := by
  have eq := trace_eq_sum_embeddings ℂ (K := ℚ) (L := K) (x := z * ζ ^ t)
  have hn (σ : K →ₐ[ℚ] ℂ) : ‖σ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, root.pow_eq_one, map_one])
      (pow_ne_zero _ hp.out.ne_zero)
  calc
    _ = ‖algebraMap ℚ ℂ (Algebra.trace ℚ K (z * ζ ^ t))‖ := by
      rw [eq_ratCast, Complex.norm_ratCast]
    _ ≤ ∑ σ : K →ₐ[ℚ] ℂ, ‖σ (z * ζ ^ t)‖ := by rw [eq]; exact norm_sum_le _ _
    _ ≤ ∑ _σ : K →ₐ[ℚ] ℂ, M := by
      apply Finset.sum_le_sum
      intro σ _
      simpa only [map_mul, map_pow, norm_mul, norm_pow, hn, one_pow, mul_one] using bound σ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]

/-- The inverse embedding coordinate estimate for a power expansion
that vanishes at an exponent in the same fiber. -/
theorem primePower_abs_coeff_le (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (c : ZMod (p ^ (a + 1)) → ℚ) (x y : ZMod (p ^ (a + 1)))
    (same : ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) x =
      ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) y)
    (zero : c y = 0) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (∑ j, c j • ζ ^ j.val)‖ ≤ M) :
    |(c x : ℝ)| ≤ 2 * M := by
  let z := ∑ j, c j • ζ ^ j.val
  let m := p ^ (a + 1)
  have mp : (0 : ℝ) < m := by exact_mod_cast (pow_pos hp.out.pos (a + 1))
  have dim : (finrank ℚ K : ℝ) ≤ m := by
    let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    rw [IsCyclotomicExtension.Rat.finrank m K]
    exact_mod_cast Nat.totient_le m
  have eq := primePower_trace_contrast root c x y same
  rw [zero, sub_zero] at eq
  have eqR : ((Algebra.trace ℚ K (z * ζ ^ (-x).val) : ℚ) : ℝ) -
      ((Algebra.trace ℚ K (z * ζ ^ (-y).val) : ℚ) : ℝ) = m * (c x : ℝ) := by
    exact_mod_cast eq
  have positive := abs_trace_primePower_mul_pow_le root z (-x).val bound
  have negative := abs_trace_primePower_mul_pow_le root z (-y).val bound
  apply (le_of_mul_le_mul_left _ mp)
  conv_lhs => rw [← abs_of_pos mp, ← abs_mul, ← eqR]
  calc
    _ ≤ |(Algebra.trace ℚ K (z * ζ ^ (-x).val) : ℝ)| +
        |(Algebra.trace ℚ K (z * ζ ^ (-y).val) : ℝ)| := abs_sub _ _
    _ ≤ (finrank ℚ K : ℝ) * M + (finrank ℚ K : ℝ) * M := add_le_add positive negative
    _ ≤ m * (2 * M) := by
      have h := mul_le_mul_of_nonneg_right dim hM
      linarith

/-- A period presentation with one omitted exponent in each fiber has a
uniform inverse embedding estimate, independent of the conductor. -/
theorem primePower_period_coord_le {n : ℕ} (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) (θ : Basis (Fin n) ℚ F)
    (cells : Fin n → Finset (ZMod (p ^ (a + 1))))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells)
    (missing : let f := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
      ∀ x, ∃ y, f x = f y ∧ ∀ i, y ∉ cells i)
    (z : F) {M : ℝ} (hM : 0 ≤ M) (bound : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ z‖ ≤ M)
    (i : Fin n) : |(θ.repr z i : ℝ)| ≤ 2 * M := by
  classical
  let m := p ^ (a + 1)
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let c (j : ZMod m) := ∑ k : Fin n, if j ∈ cells k then θ.repr z k else 0
  have nonempty : (cells i).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hz : θ i = 0 := Subtype.ext (by simpa [he, period] using pres.1 i)
    exact θ.ne_zero i hz
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨y, same, absent⟩ := missing x
  have cx : c x = θ.repr z i := by
    unfold c
    rw [Finset.sum_eq_single i, ite_eq_left hx]
    · intro k _ h
      have dis := pres.2.2 h
      exact ite_eq_right (fun hmem => Finset.disjoint_left.mp dis hmem hx)
    · simp
  have cy : c y = 0 := by simp [c, absent]
  have expansion : (z : K) = ∑ j, c j • ζ ^ j.val := by
    calc
      _ = ∑ k : Fin n, θ.repr z k • ((θ k : F) : K) := by
        have eq := congrArg F.val (θ.sum_repr z)
        change F.val z = ∑ k, θ.repr z k • F.val (θ k)
        simpa only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes] using eq.symm
      _ = _ := by
        simp only [c, Finset.sum_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [pres.1, period, Finset.smul_sum]
        simp only [ite_smul, zero_smul, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
        rfl
  rw [← cx]
  refine primePower_abs_coeff_le root c x y same cy hM fun σ => ?_
  rw [← expansion]
  exact bound (σ.comp F.val)

/-- The inverse-coordinate bound in terms of the real places used by
the filtration metric. -/
theorem primePower_period_place_coord_le {n : ℕ}
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    [IsTotallyReal F] (θ : Basis (Fin n) ℚ F)
    (cells : Fin n → Finset (ZMod (p ^ (a + 1))))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells)
    (missing : PrimePowerMissingFibers cells) (z : F) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ v : F →+* ℝ, |v z| ≤ M) (i : Fin n) : |(θ.repr z i : ℝ)| ≤ 2 * M := by
  apply primePower_period_coord_le root F θ cells pres missing z hM _ i
  intro σ
  have real : ComplexEmbedding.IsReal σ.toRingHom :=
    InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  change ‖σ.toRingHom z‖ ≤ M
  rw [← real.coe_embedding_apply z, Complex.norm_real, Real.norm_eq_abs]
  exact bound real.embedding

/-- The conductor clears each ordinary trace-dual period coordinate.
A scaled dual vector is the relative trace of a difference of two
integral powers, one at a retained exponent and one omitted. -/
theorem primePower_scaledTraceDual_integral {n : ℕ}
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1))))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells)
    (missing : PrimePowerMissingFibers cells) (i : Fin n) :
    IsIntegral ℤ ((p ^ (a + 1) : ℕ) • θ.traceDual i) := by
  classical
  let m := p ^ (a + 1)
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have nonempty : (cells i).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hz : θ i = 0 := Subtype.ext (by simpa [he, period] using pres.1 i)
    exact θ.ne_zero i hz
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨y, same, absent⟩ := missing x
  let z := Algebra.trace F K (ζ ^ (-x).val - ζ ^ (-y).val)
  have eq : m • θ.traceDual i = z := by
    apply θ.traceDual.repr.injective
    ext j
    rw [θ.traceDual_repr_apply, θ.traceDual_repr_apply, Algebra.traceForm_apply,
      Algebra.traceForm_apply, smul_mul_assoc, map_nsmul, θ.trace_traceDual_mul]
    have tj : Algebra.trace ℚ F (z * θ j) =
        Algebra.trace ℚ K ((θ j : K) * ζ ^ (-x).val) -
        Algebra.trace ℚ K ((θ j : K) * ζ ^ (-y).val) := by
      have rel : z * θ j = Algebra.trace F K ((θ j : K) * ζ ^ (-x).val) -
          Algebra.trace F K ((θ j : K) * ζ ^ (-y).val) := by
        rw [show z * θ j = θ j • z by rw [smul_eq_mul, mul_comm],
          ← (Algebra.trace F K).map_smul, Algebra.smul_def, mul_sub, map_sub]
        rfl
      rw [rel, map_sub, Algebra.trace_trace, Algebra.trace_trace]
    rw [tj, pres.1 j]
    have tx := primePowerTrace_cells root (cells j) {x}
    have ty := primePowerTrace_cells root (cells j) {y}
    simp only [Finset.sum_singleton] at tx ty
    rw [tx, ty]
    simp only [Finset.sum_sub_distrib]
    rw [same]
    have off (j : Fin n) : (∑ u ∈ cells j, if u = y then (m : ℚ) else 0) = 0 := by
      simp [absent]
    simp only [← Nat.cast_pow]
    rw [off]
    have on : x ∈ cells j ↔ j = i := by
      refine ⟨fun h => ?_, fun h => h ▸ hx⟩
      by_contra hj
      exact Finset.disjoint_left.mp (pres.2.2 hj) h hx
    simp [on, m, nsmul_eq_mul]
  rw [show (p ^ (a + 1) : ℕ) = m from rfl, eq]
  apply Algebra.isIntegral_trace (R := ℤ)
  exact ((root.isIntegral (NeZero.pos m)).pow _).sub ((root.isIntegral (NeZero.pos m)).pow _)

end PrimeFiltration
