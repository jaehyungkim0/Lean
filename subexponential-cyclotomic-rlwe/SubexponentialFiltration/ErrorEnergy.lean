import SubexponentialFiltration.SubexpParams
import PrimeFiltration.ScalarModuleIsolation
import PrimeFiltration.SmoothTotientIntegralBasis
import PrimeFiltration.CyclotomicRelativeBasis
import PrimeFiltration.SmoothTotientFixedIntegers
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SubexponentialFiltration

open QL NumberField Module PrimeFiltration Matrix

/-! ### Section 1: Mean-square trace norm -/

/-- The mean-square trace norm `(1 / [F : ℚ]) ∑_{σ : F → ℂ} ‖σ x‖²` of an element `x : F`. -/
noncomputable def meanSquareTrace (F : Type) [Field F] [NumberField F] (x : F) : ℝ :=
  (∑ σ : Place F ℂ, ‖σ x‖ ^ 2) / (Module.finrank ℚ F : ℝ)

theorem meanSquareTrace_nonneg (F : Type) [Field F] [NumberField F] (x : F) :
    0 ≤ meanSquareTrace F x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- Helper: `Fintype.card (Place F ℂ) = Module.finrank ℚ F`. -/
private theorem card_place_eq_finrank (F : Type) [Field F] [NumberField F] :
    Fintype.card (Place F ℂ) = Module.finrank ℚ F :=
  NumberField.Embeddings.card F ℂ

/-- Helper: `meanSquareTrace` equals the `QL.mean` of `‖σ x‖ ^ 2`. -/
private theorem meanSquareTrace_eq_mean (F : Type) [Field F] [NumberField F] (x : F) :
    meanSquareTrace F x = QL.mean (fun σ : Place F ℂ => ‖σ x‖ ^ 2) := rfl

theorem meanSquareTrace_eq_trace_conj_mul {F : Type} [Field F] [NumberField F]
    (conj : F →+* F) (hconj : ∀ (σ : Place F ℂ) (x : F), σ (conj x) = star (σ x)) (x : F) :
    meanSquareTrace F x = (Algebra.trace ℚ F (conj x * x) : ℝ) / (Module.finrank ℚ F : ℝ) := by
  unfold meanSquareTrace
  congr 1
  have htrace : (algebraMap ℚ ℂ (Algebra.trace ℚ F (conj x * x))) =
      ∑ σ : F →ₐ[ℚ] ℂ, σ (conj x * x) :=
    trace_eq_sum_embeddings ℂ
  have hre : (algebraMap ℚ ℂ (Algebra.trace ℚ F (conj x * x))).re =
      (Algebra.trace ℚ F (conj x * x) : ℝ) := by
    simp
  rw [← hre, htrace, Complex.re_sum]
  let e : (Place F ℂ) ≃ (F →ₐ[ℚ] ℂ) :=
    { toFun := RingHom.toRatAlgHom
      invFun := AlgHom.toRingHom
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv e (fun σ => ‖σ x‖ ^ 2) (fun τ => (τ (conj x * x)).re)]
  intro σ
  change ‖σ x‖ ^ 2 = (σ (conj x * x)).re
  rw [map_mul, hconj σ x, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- Fiberwise sum over complex embeddings of `K` grouped by their restriction to `F`. -/
private theorem sum_place_intermediateField {K : Type} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) (f : Place K ℂ → ℝ) :
    ∑ τ : Place K ℂ, f τ =
      ∑ σ : Place F ℂ,
        letI : Algebra F ℂ := σ.toAlgebra
        ∑ τ : K →ₐ[F] ℂ, f τ.toRingHom := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ : Place K ℂ => τ.comp (algebraMap F K))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let : Algebra F ℂ := σ.toAlgebra
  refine (Finset.sum_bij
    (fun (τ : K →ₐ[F] ℂ) _ => (τ.toRingHom : Place K ℂ))
    (fun τ _ => ?_)
    (fun τ₁ _ τ₂ _ h => AlgHom.coe_ringHom_injective h)
    (fun τ hτ => ?_)
    (fun _ _ => rfl)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext y
    exact τ.commutes y
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨{ τ with commutes' := fun y => RingHom.congr_fun hτ y }, Finset.mem_univ _, rfl⟩

theorem meanSquareTrace_intermediateField_eq {K : Type} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) (x : F) :
    meanSquareTrace F x = meanSquareTrace K (x : K) := by
  unfold meanSquareTrace
  have hsum : ∑ τ : Place K ℂ, ‖τ (x : K)‖ ^ 2 =
      (Module.finrank F K : ℝ) * ∑ σ : Place F ℂ, ‖σ x‖ ^ 2 := by
    rw [sum_place_intermediateField F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    let : Algebra F ℂ := σ.toAlgebra
    have hconst : ∀ τ : K →ₐ[F] ℂ, ‖τ.toRingHom (x : K)‖ ^ 2 = ‖σ x‖ ^ 2 := fun τ => by
      have hx : τ.toRingHom (algebraMap F K x) = σ x := τ.commutes x
      exact congrArg (fun z => ‖z‖ ^ 2) hx
    simp only [hconst, Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
  have hdeg : (Module.finrank ℚ K : ℝ) = (Module.finrank ℚ F : ℝ) * (Module.finrank F K : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
  have hFK : (Module.finrank F K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := F) (M := K)).ne'
  rw [hsum, hdeg]
  field_simp [hFK]

/-- Cauchy-Schwarz bound for relative trace in mean-square norm:
`meanSquareTrace F (Tr_{K/F}(z)) ≤ [K : F]² · meanSquareTrace K z`. -/
private theorem meanSquareTrace_trace_le {K : Type} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) (z : K) :
    meanSquareTrace F (Algebra.trace F K z) ≤
      (Module.finrank F K : ℝ) ^ 2 * meanSquareTrace K z := by
  unfold meanSquareTrace
  have hsum : ∑ σ : Place F ℂ, ‖σ (Algebra.trace F K z)‖ ^ 2 ≤
      (Module.finrank F K : ℝ) * ∑ τ : Place K ℂ, ‖τ z‖ ^ 2 := by
    rw [sum_place_intermediateField F, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    let : Algebra F ℂ := σ.toAlgebra
    have htr : σ (Algebra.trace F K z) = ∑ τ : K →ₐ[F] ℂ, τ z :=
      trace_eq_sum_embeddings ℂ
    rw [htr]
    calc ‖∑ τ : K →ₐ[F] ℂ, τ z‖ ^ 2
        ≤ (∑ τ : K →ₐ[F] ℂ, ‖τ z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Finset.univ.card : ℝ) * ∑ τ : K →ₐ[F] ℂ, ‖τ z‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = (Module.finrank F K : ℝ) * ∑ τ : K →ₐ[F] ℂ, ‖τ.toRingHom z‖ ^ 2 := by
          rw [Finset.card_univ, AlgHom.card]
          rfl
  have hdeg : (Module.finrank ℚ K : ℝ) = (Module.finrank ℚ F : ℝ) * (Module.finrank F K : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
  have hQF : (0 : ℝ) < (Module.finrank ℚ F : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := F))
  have hFK : (0 : ℝ) < (Module.finrank F K : ℝ) :=
    Nat.cast_pos.mpr (Module.finrank_pos (R := F) (M := K))
  calc (∑ σ : Place F ℂ, ‖σ (Algebra.trace F K z)‖ ^ 2) / (Module.finrank ℚ F : ℝ)
      ≤ ((Module.finrank F K : ℝ) * ∑ τ : Place K ℂ, ‖τ z‖ ^ 2) / (Module.finrank ℚ F : ℝ) :=
        div_le_div_of_nonneg_right hsum hQF.le
    _ = (Module.finrank F K : ℝ) ^ 2 *
          ((∑ τ : Place K ℂ, ‖τ z‖ ^ 2) / (Module.finrank ℚ K : ℝ)) := by
        rw [hdeg]
        field_simp [hQF.ne', hFK.ne']

/-! ### Section 2: Fourier orthogonality bounds for the power basis -/

/-- Helper: if `ω` is a complex primitive `M`-th root of unity, then `star ω = ω⁻¹` and `‖ω‖ = 1`. -/
private theorem isPrimitiveRoot_complex_norm_one {M : ℕ} [NeZero M] {ω : ℂ}
    (hω : IsPrimitiveRoot ω M) : ‖ω‖ = 1 := by
  have hn : ‖ω‖ ^ M = 1 := by rw [← norm_pow, hω.pow_eq_one, norm_one]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne M)).mp (hn.trans (one_pow M).symm)

private theorem isPrimitiveRoot_complex_star_mul {M : ℕ} [NeZero M] {ω : ℂ}
    (hω : IsPrimitiveRoot ω M) (k : ℕ) : star (ω ^ k) * ω ^ k = 1 := by
  rw [Complex.star_def, Complex.conj_mul', norm_pow, isPrimitiveRoot_complex_norm_one hω]
  norm_num

/-- Helper: map each complex embedding `σ : Place K ℂ` to the unique exponent `a : Fin M`
such that `ω ^ a = σ ζ`, where `ω = exp(2πi / M)`. -/
private noncomputable def embeddingExp {M : ℕ} [NeZero M]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (σ : Place K ℂ) : Fin M :=
  let hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / M)) M :=
    Complex.isPrimitiveRoot_exp M (NeZero.ne M)
  have hpow : (σ ζ) ^ M = 1 := by rw [← map_pow, root.pow_eq_one, map_one]
  let h := hω.eq_pow_of_pow_eq_one hpow
  ⟨h.choose, h.choose_spec.1⟩

private theorem embeddingExp_spec {M : ℕ} [NeZero M]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (σ : Place K ℂ) :
    (Complex.exp (2 * Real.pi * Complex.I / M)) ^ (embeddingExp root σ).1 = σ ζ := by
  unfold embeddingExp
  have hpow : (σ ζ) ^ M = 1 := by rw [← map_pow, root.pow_eq_one, map_one]
  exact ((Complex.isPrimitiveRoot_exp M (NeZero.ne M)).eq_pow_of_pow_eq_one hpow).choose_spec.2

private theorem embeddingExp_injective {M : ℕ} [NeZero M]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) :
    Function.Injective (embeddingExp root) := by
  intro σ₁ σ₂ h
  have hζ : σ₁ ζ = σ₂ ζ := by
    rw [← embeddingExp_spec root σ₁, ← embeddingExp_spec root σ₂, h]
  have halg : σ₁.toRatAlgHom = σ₂.toRatAlgHom := by
    apply (root.powerBasis ℚ).algHom_ext
    rw [root.powerBasis_gen ℚ]
    exact hζ
  exact congrArg AlgHom.toRingHom halg

theorem meanSquareTrace_power_le {M : ℕ} [NeZero M] (_hM : 3 ≤ M)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (v : Fin M.totient → ℚ) :
    meanSquareTrace K (∑ j : Fin M.totient, (v j : K) * ζ ^ j.1) ≤
      ((M : ℝ) / (M.totient : ℝ)) * ∑ j : Fin M.totient, (v j : ℝ) ^ 2 := by
  classical
  unfold meanSquareTrace
  rw [IsCyclotomicExtension.Rat.finrank M K]
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hω : IsPrimitiveRoot ω M := Complex.isPrimitiveRoot_exp M (NeZero.ne M)
  have hφ_pos : (0 : ℝ) < (M.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hφ_pos.le
  -- Rewrite each embedding value in terms of `ω ^ (embeddingExp root σ)`
  have heval : ∀ σ : Place K ℂ,
      ‖σ (∑ j : Fin M.totient, (v j : K) * ζ ^ j.1)‖ ^ 2 =
        ‖∑ j : Fin M.totient, (v j : ℂ) * ω ^ ((embeddingExp root σ).1 * j.1)‖ ^ 2 := by
    intro σ
    congr 2
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_ratCast, map_pow, ← embeddingExp_spec root σ, ← pow_mul]
  -- Bound the sum over embeddings by the full sum over `a : Fin M`
  have hle_full : ∑ σ : Place K ℂ, ‖σ (∑ j : Fin M.totient, (v j : K) * ζ ^ j.1)‖ ^ 2 ≤
      ∑ a : Fin M, ‖∑ j : Fin M.totient, (v j : ℂ) * ω ^ (a.1 * j.1)‖ ^ 2 := by
    calc ∑ σ : Place K ℂ, ‖σ (∑ j : Fin M.totient, (v j : K) * ζ ^ j.1)‖ ^ 2
        = ∑ σ : Place K ℂ,
            ‖∑ j : Fin M.totient, (v j : ℂ) * ω ^ ((embeddingExp root σ).1 * j.1)‖ ^ 2 :=
          Finset.sum_congr rfl fun σ _ => heval σ
      _ = ∑ a ∈ Finset.univ.image (embeddingExp root),
            ‖∑ j : Fin M.totient, (v j : ℂ) * ω ^ (a.1 * j.1)‖ ^ 2 := by
          rw [Finset.sum_image fun _ _ _ _ h => embeddingExp_injective root h]
      _ ≤ ∑ a : Fin M, ‖∑ j : Fin M.totient, (v j : ℂ) * ω ^ (a.1 * j.1)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  -- Compute the full sum over `a : Fin M` by orthogonality
  have hfull_eq : ∑ a : Fin M, ‖∑ j : Fin M.totient, (v j : ℂ) * ω ^ (a.1 * j.1)‖ ^ 2 =
      (M : ℝ) * ∑ j : Fin M.totient, (v j : ℝ) ^ 2 := by
    have hC : (∑ a : Fin M, (‖∑ j : Fin M.totient, (v j : ℂ) * ω ^ (a.1 * j.1)‖ ^ 2 : ℂ)) =
        ((M : ℝ) * ∑ j : Fin M.totient, (v j : ℝ) ^ 2 : ℂ) := by
      have hterm : ∀ a : Fin M,
          (‖∑ j : Fin M.totient, (v j : ℂ) * ω ^ (a.1 * j.1)‖ ^ 2 : ℂ) =
            ∑ j : Fin M.totient, ∑ k : Fin M.totient,
              ((v j : ℂ) * (v k : ℂ)) * (ω ^ j.1 * star (ω ^ k.1)) ^ a.1 := by
        intro a
        rw [← Complex.mul_conj', ← Complex.star_def, star_sum,
          Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        rw [star_mul, Complex.star_def, map_ratCast, mul_pow, ← pow_mul,
          ← map_pow, ← pow_mul, mul_comm j.1 a.1, mul_comm k.1 a.1]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      trans ∑ j : Fin M.totient, ∑ k : Fin M.totient,
          ((v j : ℂ) * (v k : ℂ)) * ∑ a : Fin M, (ω ^ j.1 * star (ω ^ k.1)) ^ a.1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
      have horth : ∀ j k : Fin M.totient,
          ∑ a : Fin M, (ω ^ j.1 * star (ω ^ k.1)) ^ a.1 = if j = k then (M : ℂ) else 0 := by
        intro j k
        set z : ℂ := ω ^ j.1 * star (ω ^ k.1)
        by_cases hjk : j = k
        · subst hjk
          have hz1 : z = 1 := by
            simp only [z, mul_comm (ω ^ j.1), isPrimitiveRoot_complex_star_mul hω]
          simp [hz1]
        · rw [ite_eq_right_iff.mpr (fun h => (hjk h).elim)]
          have hzM : z ^ M = 1 := by
            have h1 : (ω ^ j.1) ^ M = 1 := by
              rw [← pow_mul, mul_comm j.1 M, pow_mul, hω.pow_eq_one, one_pow]
            have h2 : (ω ^ k.1) ^ M = 1 := by
              rw [← pow_mul, mul_comm k.1 M, pow_mul, hω.pow_eq_one, one_pow]
            simp only [z, mul_pow, ← star_pow, h1, h2, star_one, mul_one]
          have hzne : z ≠ 1 := by
            intro hz1
            have heq : ω ^ j.1 = ω ^ k.1 := by
              have h1 := congrArg (· * ω ^ k.1) hz1
              simp only [z, mul_assoc, isPrimitiveRoot_complex_star_mul hω, mul_one,
                one_mul] at h1
              exact h1
            have hjM : j.1 ∈ (Finset.range M : Set ℕ) :=
              Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_lt_of_le j.2 (Nat.totient_le M)))
            have hkM : k.1 ∈ (Finset.range M : Set ℕ) :=
              Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_lt_of_le k.2 (Nat.totient_le M)))
            have hval : j.1 = k.1 := hω.injOn_pow hjM hkM heq
            exact hjk (Fin.ext hval)
          rw [Fin.sum_univ_eq_sum_range (fun a => z ^ a), geom_sum_eq hzne, hzM, sub_self,
            zero_div]
      simp_rw [horth]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        mul_comm _ (M : ℂ)]
      rw [← Finset.mul_sum]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq]
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hre
    exact hre
  exact hle_full.trans_eq hfull_eq

theorem meanSquareTrace_power_pow2_eq {M : ℕ} [NeZero M] (hM : 3 ≤ M) (h2 : isPow2Nat M = true)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (v : Fin M.totient → ℚ) :
    meanSquareTrace K (∑ j : Fin M.totient, (v j : K) * ζ ^ j.1) =
      ∑ j : Fin M.totient, (v j : ℝ) ^ 2 := by
  classical
  obtain ⟨k, hMk⟩ := isPow2Nat_iff.mp h2
  have hk2 : 2 ≤ k := by
    by_contra hk
    interval_cases k <;> omega
  have hφ : M.totient = 2 ^ (k - 1) := by
    rw [hMk, Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)]
    simp
  have hM2φ : M = 2 * M.totient := by
    rw [hφ, hMk, ← pow_succ']
    congr 1
    omega
  have hφ_pos : (0 : ℝ) < (M.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  unfold meanSquareTrace
  rw [IsCyclotomicExtension.Rat.finrank M K]
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hω : IsPrimitiveRoot ω M := Complex.isPrimitiveRoot_exp M (NeZero.ne M)
  -- Each embedding maps `ζ` to `ω ^ (2 * r + 1)` for a unique `r : Fin M.totient`
  have hodd : ∀ σ : Place K ℂ, (embeddingExp root σ).1 % 2 = 1 := by
    intro σ
    have hprim : IsPrimitiveRoot (ω ^ (embeddingExp root σ).1) M := by
      rw [embeddingExp_spec root σ]
      exact root.map_of_injective σ.injective
    have hcop : Nat.Coprime (embeddingExp root σ).1 M :=
      (hω.pow_iff_coprime (NeZero.pos M) _).mp hprim
    have hcop' : Nat.Coprime (embeddingExp root σ).1 (2 ^ k) := hMk ▸ hcop
    have hcop2 : Nat.Coprime (embeddingExp root σ).1 2 :=
      hcop'.coprime_dvd_right (dvd_pow_self 2 (by omega : k ≠ 0))
    have hndvd : ¬ 2 ∣ (embeddingExp root σ).1 := by
      intro hd
      have := Nat.dvd_gcd hd dvd_rfl
      rw [hcop2.gcd_eq_one] at this
      omega
    omega
  let embOdd : Place K ℂ → Fin M.totient := fun σ =>
    ⟨(embeddingExp root σ).1 / 2, by
      have hlt := (embeddingExp root σ).2
      omega⟩
  have hembOdd_spec : ∀ σ : Place K ℂ, (embeddingExp root σ).1 = 2 * (embOdd σ).1 + 1 := by
    intro σ
    have ho := hodd σ
    dsimp only [embOdd]
    omega
  have hembOdd_inj : Function.Injective embOdd := by
    intro σ₁ σ₂ h
    apply embeddingExp_injective root
    apply Fin.ext
    rw [hembOdd_spec σ₁, hembOdd_spec σ₂, h]
  have hembOdd_bij : Function.Bijective embOdd := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hembOdd_inj, ?_⟩
    rw [card_place_eq_finrank, IsCyclotomicExtension.Rat.finrank M K, Fintype.card_fin]
  let eOdd : Place K ℂ ≃ Fin M.totient := Equiv.ofBijective embOdd hembOdd_bij
  -- Reindex the sum over `Place K ℂ` to `r : Fin M.totient`
  have hsum_eq : ∑ σ : Place K ℂ, ‖σ (∑ j : Fin M.totient, (v j : K) * ζ ^ j.1)‖ ^ 2 =
      ∑ r : Fin M.totient,
        ‖∑ j : Fin M.totient, (v j : ℂ) * ω ^ ((2 * r.1 + 1) * j.1)‖ ^ 2 := by
    refine Fintype.sum_equiv eOdd _ _ fun σ => ?_
    congr 2
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_ratCast, map_pow, ← embeddingExp_spec root σ, ← pow_mul, hembOdd_spec σ]
    rfl
  rw [hsum_eq]
  -- Evaluate the odd-index Fourier sum in `ℂ`
  have hodd_sum : ∑ r : Fin M.totient,
      ‖∑ j : Fin M.totient, (v j : ℂ) * ω ^ ((2 * r.1 + 1) * j.1)‖ ^ 2 =
      (M.totient : ℝ) * ∑ j : Fin M.totient, (v j : ℝ) ^ 2 := by
    have hC : (∑ r : Fin M.totient,
          (‖∑ j : Fin M.totient, (v j : ℂ) * ω ^ ((2 * r.1 + 1) * j.1)‖ ^ 2 : ℂ)) =
        ((M.totient : ℝ) * ∑ j : Fin M.totient, (v j : ℝ) ^ 2 : ℂ) := by
      have hterm : ∀ r : Fin M.totient,
          (‖∑ j : Fin M.totient, (v j : ℂ) * ω ^ ((2 * r.1 + 1) * j.1)‖ ^ 2 : ℂ) =
            ∑ j : Fin M.totient, ∑ l : Fin M.totient,
              ((v j : ℂ) * (v l : ℂ)) *
                ((ω ^ j.1 * star (ω ^ l.1)) * ((ω ^ j.1 * star (ω ^ l.1)) ^ 2) ^ r.1) := by
        intro r
        rw [← Complex.mul_conj', ← Complex.star_def, star_sum,
          Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [star_mul, show star (v l : ℂ) = (v l : ℂ) by rw [Complex.star_def, map_ratCast]]
        have hpow_z : (ω ^ j.1 * star (ω ^ l.1)) * ((ω ^ j.1 * star (ω ^ l.1)) ^ 2) ^ r.1 =
            ω ^ ((2 * r.1 + 1) * j.1) * star (ω ^ ((2 * r.1 + 1) * l.1)) := by
          rw [← pow_mul, ← pow_succ', mul_pow, ← pow_mul, ← star_pow, ← pow_mul,
            mul_comm j.1 _, mul_comm l.1 _]
        rw [hpow_z]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      trans ∑ j : Fin M.totient, ∑ l : Fin M.totient,
          ((v j : ℂ) * (v l : ℂ)) * (ω ^ j.1 * star (ω ^ l.1)) *
            ∑ r : Fin M.totient, ((ω ^ j.1 * star (ω ^ l.1)) ^ 2) ^ r.1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      have horth : ∀ j l : Fin M.totient,
          ∑ r : Fin M.totient, ((ω ^ j.1 * star (ω ^ l.1)) ^ 2) ^ r.1 =
            if j = l then (M.totient : ℂ) else 0 := by
        intro j l
        set z : ℂ := ω ^ j.1 * star (ω ^ l.1)
        by_cases hjl : j = l
        · subst hjl
          have hz1 : z = 1 := by
            simp only [z, mul_comm (ω ^ j.1), isPrimitiveRoot_complex_star_mul hω]
          simp [hz1]
        · rw [ite_eq_right_iff.mpr (fun h => (hjl h).elim)]
          have hz2φ : (z ^ 2) ^ M.totient = 1 := by
            rw [← pow_mul, ← hM2φ]
            have h1 : (ω ^ j.1) ^ M = 1 := by
              rw [← pow_mul, mul_comm j.1 M, pow_mul, hω.pow_eq_one, one_pow]
            have h2 : (ω ^ l.1) ^ M = 1 := by
              rw [← pow_mul, mul_comm l.1 M, pow_mul, hω.pow_eq_one, one_pow]
            simp only [z, mul_pow, ← star_pow, h1, h2, star_one, mul_one]
          have hz2ne : z ^ 2 ≠ 1 := by
            intro hz2
            have heq : ω ^ (2 * j.1) = ω ^ (2 * l.1) := by
              have h1 := congrArg (· * ω ^ (2 * l.1)) hz2
              have hsq : z ^ 2 = ω ^ (2 * j.1) * star (ω ^ (2 * l.1)) := by
                simp only [z, mul_pow, ← pow_mul, ← star_pow, mul_comm j.1 2, mul_comm l.1 2]
              rw [hsq, mul_assoc, isPrimitiveRoot_complex_star_mul hω, mul_one, one_mul] at h1
              exact h1
            have hjM : 2 * j.1 ∈ (Finset.range M : Set ℕ) :=
              Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
            have hlM : 2 * l.1 ∈ (Finset.range M : Set ℕ) :=
              Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
            have hval : 2 * j.1 = 2 * l.1 := hω.injOn_pow hjM hlM heq
            exact hjl (Fin.ext (by omega))
          rw [Fin.sum_univ_eq_sum_range (fun r => (z ^ 2) ^ r), geom_sum_eq hz2ne, hz2φ,
            sub_self, zero_div]
      simp_rw [horth]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have hdiag : ∀ j : Fin M.totient, ω ^ j.1 * star (ω ^ j.1) = 1 := fun j => by
        rw [mul_comm, isPrimitiveRoot_complex_star_mul hω]
      simp_rw [hdiag, mul_one, mul_comm _ (M.totient : ℂ)]
      rw [← Finset.mul_sum]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq]
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hre
    exact hre
  rw [hodd_sum, mul_div_cancel_left₀ _ hφ_pos.ne']

/-! ### Section 3: Specified integral basis predicates and existence -/

/-- The power integral basis predicate for `F = K = ℚ(ζ_M)`. -/
def IsPowerIntegralBasis {M : ℕ} [NeZero M]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (_root : IsPrimitiveRoot ζ M) (F : IntermediateField ℚ K)
    (β : Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F)) : Prop :=
  Module.finrank ℚ F = M.totient ∧ ∀ j : Fin (Module.finrank ℚ F), ((β j : F) : K) = ζ ^ j.1

/-- The trace-Hermite integral basis predicate for an arbitrary subfield `F ⊆ K`. -/
def IsTraceHermiteBasis {M : ℕ} [NeZero M]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (_root : IsPrimitiveRoot ζ M) (F : IntermediateField ℚ K)
    (β : Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F)) : Prop :=
  ∃ (idx : Fin (Module.finrank ℚ F) ↪ Fin M.totient)
    (t : Basis (Fin (Module.finrank ℚ F)) ℚ F),
    (∀ i, t i = Algebra.trace F K (ζ ^ (idx i).1)) ∧
    (∀ i j, |t.repr (β i : F) j| ≤ 1)

/-- The specified integral basis of `𝓞 F`: the power basis when `F = K`, and a trace-Hermite
basis when `F ⊂neq K`. -/
def IsSpecifiedBasis {M : ℕ} [NeZero M]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (F : IntermediateField ℚ K)
    (β : Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F)) : Prop :=
  if Module.finrank ℚ F = M.totient then
    IsPowerIntegralBasis root F β
  else
    IsTraceHermiteBasis root F β

theorem exists_powerIntegralBasis {M : ℕ} [NeZero M]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (F : IntermediateField ℚ K)
    (hF : Module.finrank ℚ F = M.totient) :
    ∃ β : Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F), IsPowerIntegralBasis root F β := by
  have htop : F.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hF.trans (IsCyclotomicExtension.Rat.finrank M K).symm)
  have hmem : ∀ x : K, x ∈ F := fun x => by
    change x ∈ F.toSubmodule
    rw [htop]
    trivial
  -- Equivalence `𝓞 K ≃ₗ[ℤ] 𝓞 F` preserving the ambient value in `K`
  have hint_iff : ∀ x : K, IsIntegral ℤ x ↔ IsIntegral ℤ (⟨x, hmem x⟩ : F) := fun x =>
    isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := K) (x := ⟨x, hmem x⟩)
  let eO : 𝓞 K ≃ₗ[ℤ] 𝓞 F :=
    { toFun := fun x => ⟨⟨(x : K), hmem (x : K)⟩, (hint_iff (x : K)).mp x.2⟩
      invFun := fun y => ⟨((y : F) : K), (hint_iff ((y : F) : K)).mpr y.2⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => Subtype.ext (Subtype.ext rfl)
      map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl)
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
  let ib := root.integralPowerBasis
  have hdim : ib.dim = Module.finrank ℚ F :=
    root.integralPowerBasis_dim.trans hF.symm
  let β : Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F) :=
    (ib.basis.reindex (finCongr hdim)).map eO
  refine ⟨β, hF, fun j => ?_⟩
  rw [Basis.map_apply, Basis.reindex_apply]
  change (algebraMap (𝓞 K) K) (ib.basis ((finCongr hdim).symm j)) = ζ ^ j.1
  rw [ib.basis_eq_pow, show ib.gen = root.toInteger from root.integralPowerBasis_gen, map_pow]
  rfl

theorem exists_traceHermiteBasis {M : ℕ} [NeZero M]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (F : IntermediateField ℚ K) :
    ∃ β : Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F), IsTraceHermiteBasis root F β := by
  classical
  let T : K →ₗ[ℚ] F := (Algebra.trace F K).restrictScalars ℚ
  let P := (root.powerBasis ℚ).basis
  have hdim : (root.powerBasis ℚ).dim = M.totient :=
    (root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank M K)
  have hP : ∀ i : Fin (root.powerBasis ℚ).dim, P i = ζ ^ i.1 := fun i => by
    change (root.powerBasis ℚ).basis i = _
    rw [(root.powerBasis ℚ).basis_eq_pow, root.powerBasis_gen ℚ]
  let s : Set F := Set.range (fun i : Fin M.totient => T (ζ ^ i.1))
  have hs_eq : s = T '' Set.range P := by
    ext y
    simp only [s, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨P (i.cast hdim.symm), ⟨i.cast hdim.symm, rfl⟩, by rw [hP]; rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i.cast hdim, by rw [hP]; rfl⟩
  have spanQ : ⊤ ≤ Submodule.span ℚ s := by
    have hsurj : LinearMap.range T = ⊤ :=
      LinearMap.range_eq_top.mpr (Algebra.trace_surjective F K)
    rw [hs_eq, ← T.map_span, P.span_eq, Submodule.map_top, hsurj]
  let B := Basis.ofSpan spanQ
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis B).symm
  let t : Basis (Fin (Module.finrank ℚ F)) ℚ F := B.reindex e
  have ht_mem : ∀ i : Fin (Module.finrank ℚ F), ∃ k : Fin M.totient,
      t i = Algebra.trace F K (ζ ^ k.1) := by
    intro i
    obtain ⟨k, hk⟩ := Basis.ofSpan_subset spanQ (Set.mem_range_self (e.symm i))
    exact ⟨k, by rw [Basis.reindex_apply, ← hk]; rfl⟩
  let idxFun : Fin (Module.finrank ℚ F) → Fin M.totient := fun i => (ht_mem i).choose
  have hidx_spec : ∀ i, t i = Algebra.trace F K (ζ ^ (idxFun i).1) :=
    fun i => (ht_mem i).choose_spec
  have hidx_inj : Function.Injective idxFun := by
    intro i₁ i₂ h
    apply t.injective
    rw [hidx_spec i₁, hidx_spec i₂, h]
  let idx : Fin (Module.finrank ℚ F) ↪ Fin M.totient := ⟨idxFun, hidx_inj⟩
  have hint : ∀ i, IsIntegral ℤ (t i) := by
    intro i
    rw [hidx_spec i]
    exact Algebra.isIntegral_trace (R := ℤ) ((root.isIntegral (NeZero.pos M)).pow _)
  obtain ⟨β, hbox⟩ := exists_integerBasis_in_unitBox t hint
  refine ⟨β, idx, t, hidx_spec, fun i j => ?_⟩
  rw [abs_of_nonneg (hbox i j).1]
  exact (hbox i j).2

theorem exists_specifiedBasis {M : ℕ} [NeZero M]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (F : IntermediateField ℚ K) :
    ∃ β : Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F), IsSpecifiedBasis root F β := by
  unfold IsSpecifiedBasis
  split_ifs with hF
  · exact exists_powerIntegralBasis root F hF
  · exact exists_traceHermiteBasis root F

/-! ### Section 4: Lemma 1 (mean-square error energy bounds) -/

theorem lemma1_full_pow2 {M H : ℕ} [NeZero M] (hM : 3 ≤ M) (h2 : isPow2Nat M = true)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (F : IntermediateField ℚ K)
    {β : Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F)}
    (hβ : IsPowerIntegralBasis root F β) {e : 𝓞 F} (he : InErrorBox β H e) :
    meanSquareTrace F (e : F) ≤ (M.totient : ℝ) * (H : ℝ) ^ 2 := by
  rw [meanSquareTrace_intermediateField_eq F (e : F)]
  let v : Fin M.totient → ℚ := fun j => (β.repr e (j.cast hβ.1.symm) : ℚ)
  have he_eq : ((e : F) : K) = ∑ j : Fin M.totient, (v j : K) * ζ ^ j.1 := by
    have hrepr : e = ∑ j : Fin (Module.finrank ℚ F), β.repr e j • β j := (β.sum_repr e).symm
    conv_lhs => rw [hrepr]
    change algebraMap F K (algebraMap (𝓞 F) F (∑ j, β.repr e j • β j)) = _
    rw [map_sum, map_sum]
    refine Fintype.sum_equiv (finCongr hβ.1) _ _ fun j => ?_
    rw [map_zsmul, map_zsmul, zsmul_eq_mul]
    have hβj : algebraMap F K (algebraMap (𝓞 F) F (β j)) = ζ ^ j.1 := hβ.2 j
    rw [hβj]
    have hcast : Fin.cast hβ.1.symm (Fin.cast hβ.1 j) = j := Fin.ext rfl
    simp only [v, Rat.cast_intCast, finCongr_apply, Fin.val_cast, hcast]
  rw [he_eq, meanSquareTrace_power_pow2_eq hM h2 root v]
  calc ∑ j : Fin M.totient, (v j : ℝ) ^ 2
      ≤ ∑ _j : Fin M.totient, (H : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj : |(v j : ℝ)| ≤ (H : ℝ) := by
          simpa [v] using (Int.cast_le (R := ℝ)).mpr (he (j.cast hβ.1.symm))
        rw [← sq_abs (v j : ℝ)]
        exact pow_le_pow_left₀ (abs_nonneg _) hj 2
    _ = (M.totient : ℝ) * (H : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

theorem lemma1_full_general {M H : ℕ} [NeZero M] (hM : 3 ≤ M)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (F : IntermediateField ℚ K)
    {β : Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F)}
    (hβ : IsPowerIntegralBasis root F β) {e : 𝓞 F} (he : InErrorBox β H e) :
    meanSquareTrace F (e : F) ≤ (M : ℝ) * (H : ℝ) ^ 2 := by
  rw [meanSquareTrace_intermediateField_eq F (e : F)]
  let v : Fin M.totient → ℚ := fun j => (β.repr e (j.cast hβ.1.symm) : ℚ)
  have he_eq : ((e : F) : K) = ∑ j : Fin M.totient, (v j : K) * ζ ^ j.1 := by
    have hrepr : e = ∑ j : Fin (Module.finrank ℚ F), β.repr e j • β j := (β.sum_repr e).symm
    conv_lhs => rw [hrepr]
    change algebraMap F K (algebraMap (𝓞 F) F (∑ j, β.repr e j • β j)) = _
    rw [map_sum, map_sum]
    refine Fintype.sum_equiv (finCongr hβ.1) _ _ fun j => ?_
    rw [map_zsmul, map_zsmul, zsmul_eq_mul]
    have hβj : algebraMap F K (algebraMap (𝓞 F) F (β j)) = ζ ^ j.1 := hβ.2 j
    rw [hβj]
    have hcast : Fin.cast hβ.1.symm (Fin.cast hβ.1 j) = j := Fin.ext rfl
    simp only [v, Rat.cast_intCast, finCongr_apply, Fin.val_cast, hcast]
  rw [he_eq]
  have hφ_pos : (0 : ℝ) < (M.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  calc meanSquareTrace K (∑ j : Fin M.totient, (v j : K) * ζ ^ j.1)
      ≤ ((M : ℝ) / (M.totient : ℝ)) * ∑ j : Fin M.totient, (v j : ℝ) ^ 2 :=
        meanSquareTrace_power_le hM root v
    _ ≤ ((M : ℝ) / (M.totient : ℝ)) * ((M.totient : ℝ) * (H : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ j : Fin M.totient, (v j : ℝ) ^ 2
            ≤ ∑ _j : Fin M.totient, (H : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hj : |(v j : ℝ)| ≤ (H : ℝ) := by
                simpa [v] using (Int.cast_le (R := ℝ)).mpr (he (j.cast hβ.1.symm))
              rw [← sq_abs (v j : ℝ)]
              exact pow_le_pow_left₀ (abs_nonneg _) hj 2
          _ = (M.totient : ℝ) * (H : ℝ) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
    _ = (M : ℝ) * (H : ℝ) ^ 2 := by
        field_simp [hφ_pos.ne']

theorem lemma1_subfield {M H : ℕ} [NeZero M] (hM : 3 ≤ M)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (F : IntermediateField ℚ K)
    {β : Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F)}
    (hβ : IsTraceHermiteBasis root F β) {e : 𝓞 F} (he : InErrorBox β H e) :
    meanSquareTrace F (e : F) ≤
      (M : ℝ) * (M.totient : ℝ) * (Module.finrank ℚ F : ℝ) * (H : ℝ) ^ 2 := by
  classical
  let d := Module.finrank ℚ F
  obtain ⟨idx, t, ht, hbox⟩ := hβ
  let v : Fin d → ℚ := fun j => t.repr (e : F) j
  -- Bound each `|v j| ≤ d * H`
  have hv_bound : ∀ j : Fin d, |(v j : ℝ)| ≤ (d : ℝ) * (H : ℝ) := by
    intro j
    have he_sum : (e : F) = ∑ i : Fin d, ((β.repr e i : ℤ) : ℚ) • (β i : F) := by
      have hrepr : e = ∑ i : Fin d, β.repr e i • β i := (β.sum_repr e).symm
      conv_lhs => rw [hrepr]
      change algebraMap (𝓞 F) F (∑ i, β.repr e i • β i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, zsmul_eq_mul, Algebra.smul_def, map_intCast]
    have hvj : v j = ∑ i : Fin d, (β.repr e i : ℚ) * t.repr (β i : F) j := by
      simp only [v, he_sum, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hvj]
    push_cast
    calc |∑ i : Fin d, (β.repr e i : ℝ) * (t.repr (β i : F) j : ℝ)|
        ≤ ∑ i : Fin d, |(β.repr e i : ℝ) * (t.repr (β i : F) j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, (H : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          have hi : |(β.repr e i : ℝ)| ≤ (H : ℝ) := by exact_mod_cast he i
          have hti : |(t.repr (β i : F) j : ℝ)| ≤ 1 := by exact_mod_cast hbox i j
          calc |(β.repr e i : ℝ)| * |(t.repr (β i : F) j : ℝ)|
              ≤ (H : ℝ) * 1 := mul_le_mul hi hti (abs_nonneg _) (Nat.cast_nonneg H)
            _ = (H : ℝ) := mul_one _
      _ = (d : ℝ) * (H : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  -- Zero-pad `v` along `idx : Fin d ↪ Fin M.totient`
  let v' : Fin M.totient → ℚ := fun k =>
    if h : ∃ j : Fin d, idx j = k then v h.choose else 0
  have hv'_idx : ∀ j : Fin d, v' (idx j) = v j := by
    intro j
    dsimp only [v']
    split_ifs with h
    · exact congrArg v (idx.injective h.choose_spec)
    · exact (h ⟨j, rfl⟩).elim
  have hv'_zero : ∀ k : Fin M.totient, k ∉ Finset.univ.image idx → v' k = 0 := by
    intro k hk
    dsimp only [v']
    split_ifs with h
    · exact (hk (Finset.mem_image.mpr ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩)).elim
    · rfl
  -- Define `z = ∑ k, v' k * ζ ^ k` and show `Tr_{K/F}(z) = e`
  let z : K := ∑ k : Fin M.totient, (v' k : K) * ζ ^ k.1
  have hz_eq : z = ∑ j : Fin d, (v j : K) * ζ ^ (idx j).1 := by
    dsimp only [z]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
    · rw [Finset.sum_image fun _ _ _ _ h => idx.injective h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hv'_idx j]
    · intro k _ hk
      rw [hv'_zero k hk, Rat.cast_zero, zero_mul]
  have htr_z : Algebra.trace F K z = (e : F) := by
    rw [hz_eq, map_sum]
    conv_rhs => rw [← t.sum_repr (e : F)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsmul : (v j : K) * ζ ^ (idx j).1 = (v j : F) • ζ ^ (idx j).1 := by
      simp [Algebra.smul_def]
    rw [hsmul, map_smul, ← ht j]
    simp [v, Algebra.smul_def]
  -- Bound `∑ k, (v' k)^2 ≤ d^3 * H^2`
  have hv'_sq : ∑ k : Fin M.totient, (v' k : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 * (H : ℝ) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))]
    · rw [Finset.sum_image fun _ _ _ _ h => idx.injective h]
      calc ∑ j : Fin d, (v' (idx j) : ℝ) ^ 2
          = ∑ j : Fin d, (v j : ℝ) ^ 2 :=
            Finset.sum_congr rfl fun j _ => by rw [hv'_idx j]
        _ ≤ ∑ _j : Fin d, ((d : ℝ) * (H : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← sq_abs (v j : ℝ)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hv_bound j) 2
        _ = (d : ℝ) ^ 3 * (H : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    · intro k _ hk
      rw [hv'_zero k hk, Rat.cast_zero, zero_pow (by decide)]
  -- Combine trace Cauchy-Schwarz and power-basis Fourier bound
  have hdeg : (d : ℝ) * (Module.finrank F K : ℝ) = (M.totient : ℝ) := by
    have h := Module.finrank_mul_finrank ℚ F K
    rw [IsCyclotomicExtension.Rat.finrank M K] at h
    exact_mod_cast h
  have hφ_pos : (0 : ℝ) < (M.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  calc meanSquareTrace F (e : F)
      = meanSquareTrace F (Algebra.trace F K z) := by rw [htr_z]
    _ ≤ (Module.finrank F K : ℝ) ^ 2 * meanSquareTrace K z :=
        meanSquareTrace_trace_le F z
    _ ≤ (Module.finrank F K : ℝ) ^ 2 *
          (((M : ℝ) / (M.totient : ℝ)) * ∑ k : Fin M.totient, (v' k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (meanSquareTrace_power_le hM root v') (sq_nonneg _)
    _ ≤ (Module.finrank F K : ℝ) ^ 2 *
          (((M : ℝ) / (M.totient : ℝ)) * ((d : ℝ) ^ 3 * (H : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv'_sq (by positivity)) (sq_nonneg _)
    _ = (M : ℝ) * (M.totient : ℝ) * (d : ℝ) * (H : ℝ) ^ 2 := by
        have h1 : (Module.finrank F K : ℝ) ^ 2 * (d : ℝ) ^ 3 =
            (M.totient : ℝ) ^ 2 * (d : ℝ) := by
          rw [← hdeg]
          ring
        calc (Module.finrank F K : ℝ) ^ 2 *
              (((M : ℝ) / (M.totient : ℝ)) * ((d : ℝ) ^ 3 * (H : ℝ) ^ 2))
            = ((M : ℝ) / (M.totient : ℝ)) * ((Module.finrank F K : ℝ) ^ 2 * (d : ℝ) ^ 3) *
                (H : ℝ) ^ 2 := by ring
          _ = ((M : ℝ) / (M.totient : ℝ)) * ((M.totient : ℝ) ^ 2 * (d : ℝ)) * (H : ℝ) ^ 2 := by
              rw [h1]
          _ = (M : ℝ) * (M.totient : ℝ) * (d : ℝ) * (H : ℝ) ^ 2 := by
              field_simp [hφ_pos.ne']

theorem lemma1_errorEnergy {M H : ℕ} [NeZero M] (hM : 3 ≤ M)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (F : IntermediateField ℚ K)
    {β : Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F)}
    (hβ : IsSpecifiedBasis root F β) {e : 𝓞 F} (he : InErrorBox β H e) :
    meanSquareTrace F (e : F) ≤ (subexpErrorEnergyCap M (Module.finrank ℚ F) H : ℝ) := by
  unfold IsSpecifiedBasis at hβ
  unfold subexpErrorEnergyCap
  split_ifs at hβ ⊢ with hF h2
  · push_cast
    exact lemma1_full_pow2 hM h2 root F hβ he
  · push_cast
    exact lemma1_full_general hM root F hβ he
  · push_cast
    exact lemma1_subfield hM root F hβ he

/-! ### Section 5: AM-GM planted-line bound -/

private theorem recoveryWeightMetric_squaredNormAt' {F : Type} [Field F] {r : ℕ}
    (weights : Fin r → ℚ) (pos : ∀ i, 0 < weights i) (v : Place F ℂ) (x : Fin r → F) :
    (recoveryWeightMetric weights pos).squaredNormAt v x =
      ∑ i : Fin r, (weights i : ℝ) * ‖v (x i)‖ ^ 2 := by
  change ((star (atPlace v x) ⬝ᵥ Matrix.diagonal (fun i => (weights i : ℂ)) *ᵥ
      atPlace v x)).re = _
  simp only [dotProduct, Matrix.mulVec_diagonal, atPlace, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (star (v (x i)) * ((weights i : ℂ) * v (x i))).re = _
  rw [← Complex.ofReal_ratCast, mul_left_comm, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem metric_submoduleSlope_span_singleton' {F : Type} [Field F] [NumberField F]
    {r : ℕ} (h : Metric F (Fin r) ℂ) {x : Fin r → F} (hx : x ≠ 0) :
    h.submoduleSlope (Submodule.span (𝓞 F) {x}) = -(QL.mean fun v => Real.log (h.normAt v x)) := by
  have hrk : QL.moduleRank (Submodule.span (𝓞 F) {x}) = 1 := by
    have hspan : Submodule.span F ((Submodule.span (𝓞 F) {x} : Submodule (𝓞 F) (Fin r → F)) :
        Set (Fin r → F)) = Submodule.span F {x} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro y hy
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hy
        obtain ⟨c, rfl⟩ := hy
        exact Submodule.smul_mem _ (c : F) (Submodule.subset_span (Set.mem_singleton x))
      · exact Submodule.span_mono (fun y hy => Submodule.subset_span hy)
    change Module.finrank F
      (Submodule.span F ((Submodule.span (𝓞 F) {x} : Submodule (𝓞 F) (Fin r → F)) :
        Set (Fin r → F))) = 1
    rw [hspan, finrank_span_singleton hx]
  have hdeg : h.degree (Submodule.span (𝓞 F) {x}) =
      -(QL.mean fun v => Real.log (h.normAt v x)) := by
    rw [← idealLine_one x, h.deg_idealLine one_ne_zero hx]
    simp
  rw [Metric.submoduleSlope, hrk, hdeg]
  simp

theorem scalarLine_plantedRatio_le_of_meanSquare {F : Type} [Field F] [NumberField F]
    {U w : ℝ} {wh : ℚ} {e₁ e₂ : 𝓞 F}
    (_hU : 0 < U) (hw : 0 < w) (hh : 0 < wh)
    (hwSq : (wh : ℝ) = w ^ 2) (h2U : 2 * U ≤ w ^ 2)
    (he₁ : meanSquareTrace F (e₁ : F) ≤ U)
    (he₂ : meanSquareTrace F (e₂ : F) ≤ U) :
    let augmentedWeight : Fin 3 → ℚ := ![1, wh, 1]
    let augmentedPos : ∀ i, 0 < augmentedWeight i := fun i => by
      fin_cases i <;> [exact zero_lt_one; exact hh; exact zero_lt_one]
    let h := recoveryWeightMetric augmentedWeight augmentedPos
    let zStar : Fin 3 → F := ![(e₁ : F), 1, (e₂ : F)]
    let a := Real.exp (-h.submoduleSlope (Submodule.span (𝓞 F) {zStar}))
    w ^ 2 ≤ a ^ 2 ∧ a ^ 2 ≤ 2 * w ^ 2 ∧ a ^ 2 / w ≤ 2 * w := by
  intro augmentedWeight augmentedPos h zStar a
  have hzStar_ne : zStar ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [zStar] at h1
  have hsq_eval : ∀ σ : Place F ℂ,
      h.squaredNormAt σ zStar = ‖σ (e₁ : F)‖ ^ 2 + w ^ 2 + ‖σ (e₂ : F)‖ ^ 2 := by
    intro σ
    rw [recoveryWeightMetric_squaredNormAt', Fin.sum_univ_three]
    simp only [augmentedWeight, zStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Rat.cast_one, one_mul, map_one,
      norm_one, one_pow, mul_one, hwSq]
  have hsq_ge : ∀ σ : Place F ℂ, w ^ 2 ≤ h.squaredNormAt σ zStar := by
    intro σ
    rw [hsq_eval σ]
    have h1 : 0 ≤ ‖σ (e₁ : F)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖σ (e₂ : F)‖ ^ 2 := sq_nonneg _
    linarith
  have ha_sq_eq : a ^ 2 = Real.exp (QL.mean fun σ : Place F ℂ =>
      Real.log (h.squaredNormAt σ zStar)) := by
    have h1 : a ^ 2 = Real.exp (2 * (-h.submoduleSlope (Submodule.span (𝓞 F) {zStar}))) := by
      simp only [a, ← Real.exp_nat_mul]
      norm_num
    rw [h1, metric_submoduleSlope_span_singleton' h hzStar_ne, neg_neg]
    congr 1
    have hnorm_log : ∀ σ : Place F ℂ,
        Real.log (h.normAt σ zStar) = Real.log (h.squaredNormAt σ zStar) / 2 := fun σ => by
      rw [← h.normAt_sq σ zStar, Real.log_pow]
      ring
    simp_rw [hnorm_log]
    unfold QL.mean
    rw [← Finset.sum_div]
    ring
  -- Lower bound: `w ^ 2 ≤ a ^ 2`
  have hlo : w ^ 2 ≤ a ^ 2 := by
    rw [ha_sq_eq]
    have hlog : Real.log (w ^ 2) ≤
        QL.mean fun σ : Place F ℂ => Real.log (h.squaredNormAt σ zStar) := by
      calc Real.log (w ^ 2)
          = QL.mean (fun _ : Place F ℂ => Real.log (w ^ 2)) := (QL.mean_const _).symm
        _ ≤ QL.mean fun σ : Place F ℂ => Real.log (h.squaredNormAt σ zStar) :=
            QL.mean_le_mean fun σ => Real.log_le_log (sq_pos_of_pos hw) (hsq_ge σ)
    calc w ^ 2 = Real.exp (Real.log (w ^ 2)) := (Real.exp_log (sq_pos_of_pos hw)).symm
      _ ≤ Real.exp (QL.mean fun σ : Place F ℂ => Real.log (h.squaredNormAt σ zStar)) :=
          Real.exp_le_exp.mpr hlog
  -- Upper bound: `a ^ 2 ≤ 2 * w ^ 2` via `log(x / (2 w^2)) ≤ x / (2 w^2) - 1`
  have hhi : a ^ 2 ≤ 2 * w ^ 2 := by
    have h2w2 : 0 < 2 * w ^ 2 := by positivity
    have hdeg_ne : (Module.finrank ℚ F : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne'
    have hmean_sq : QL.mean (fun σ : Place F ℂ => h.squaredNormAt σ zStar) ≤ 2 * w ^ 2 := by
      have hsum_mean : QL.mean (fun σ : Place F ℂ => h.squaredNormAt σ zStar) =
          meanSquareTrace F (e₁ : F) + w ^ 2 + meanSquareTrace F (e₂ : F) := by
        simp_rw [hsq_eval]
        rw [meanSquareTrace_eq_mean, meanSquareTrace_eq_mean]
        unfold QL.mean
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          card_place_eq_finrank, nsmul_eq_mul]
        field_simp [hdeg_ne]
      rw [hsum_mean]
      linarith
    have hlog_le : QL.mean (fun σ : Place F ℂ => Real.log (h.squaredNormAt σ zStar)) ≤
        Real.log (2 * w ^ 2) := by
      have hpt : ∀ σ : Place F ℂ,
          Real.log (h.squaredNormAt σ zStar) - Real.log (2 * w ^ 2) ≤
            h.squaredNormAt σ zStar / (2 * w ^ 2) - 1 := fun σ => by
        have hpos : 0 < h.squaredNormAt σ zStar := lt_of_lt_of_le (sq_pos_of_pos hw) (hsq_ge σ)
        rw [← Real.log_div hpos.ne' h2w2.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hpos h2w2)
      have havg := QL.mean_le_mean hpt
      have hlhs : QL.mean (fun σ : Place F ℂ =>
            Real.log (h.squaredNormAt σ zStar) - Real.log (2 * w ^ 2)) =
          QL.mean (fun σ : Place F ℂ => Real.log (h.squaredNormAt σ zStar)) -
            Real.log (2 * w ^ 2) := by
        unfold QL.mean
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          card_place_eq_finrank, nsmul_eq_mul]
        field_simp [hdeg_ne]
      have hrhs : QL.mean (fun σ : Place F ℂ => h.squaredNormAt σ zStar / (2 * w ^ 2) - 1) =
          QL.mean (fun σ : Place F ℂ => h.squaredNormAt σ zStar) / (2 * w ^ 2) - 1 := by
        unfold QL.mean
        simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
          card_place_eq_finrank, nsmul_eq_mul]
        field_simp [hdeg_ne, h2w2.ne']
      rw [hlhs, hrhs] at havg
      have hdiv_le : QL.mean (fun σ : Place F ℂ => h.squaredNormAt σ zStar) / (2 * w ^ 2) ≤ 1 :=
        (div_le_one h2w2).mpr hmean_sq
      linarith
    rw [ha_sq_eq]
    calc Real.exp (QL.mean fun σ : Place F ℂ => Real.log (h.squaredNormAt σ zStar))
        ≤ Real.exp (Real.log (2 * w ^ 2)) := Real.exp_le_exp.mpr hlog_le
      _ = 2 * w ^ 2 := Real.exp_log h2w2
  refine ⟨hlo, hhi, ?_⟩
  calc a ^ 2 / w ≤ (2 * w ^ 2) / w := div_le_div_of_nonneg_right hhi hw.le
    _ = 2 * w := by field_simp [hw.ne']

end SubexponentialFiltration
