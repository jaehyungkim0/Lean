import PrimeFiltration.PrimePublicLattice
import Mathlib.Analysis.Complex.ExponentialBounds

namespace PrimeFiltration

open NumberField QL Ideal MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ## Cardinality of `PrimeResidue F q` for any number field `F` -/

theorem scalarResidue_card {F : Type} [Field F] [NumberField F] (q : ℕ) [NeZero q] :
    Nat.card (PrimeResidue F q) = q ^ Module.finrank ℚ F := by
  change Ideal.absNorm (Ideal.span {(q : 𝓞 F)}) = _
  rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank]

/-! ## Nonunit probability bound `Pr(Uᶜ) ≤ n / q` for prime `q` -/

private theorem scalar_prime_card_mul_absNorm {F : Type} [Field F] [NumberField F]
    (q : ℕ) [NeZero q] {I : Ideal (𝓞 F)} (hI : Ideal.span {(q : 𝓞 F)} ≤ I) :
    Nat.card (I.map (primeReduce F q)) * Ideal.absNorm I = q ^ Module.finrank ℚ F := by
  have hs : Function.Surjective (primeReduce F q) := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (primeReduce F q) = Ideal.span {(q : 𝓞 F)} := Ideal.mk_ker
  have hi : (I.toAddSubgroup.map (primeReduce F q).toAddMonoidHom).index = Ideal.absNorm I :=
    I.toAddSubgroup.index_map_eq hs (hker.trans_le hI)
  rw [← scalarResidue_card (F := F) q,
    ← (I.toAddSubgroup.map (primeReduce F q).toAddMonoidHom).card_mul_index, hi]
  exact congrArg (· * _) (Nat.card_congr (.subtypeEquivRight fun _ => mem_map_iff_of_surjective _ hs))

private theorem scalar_prime_le_absNorm {F : Type} [Field F] [NumberField F]
    {q : ℕ} [hq : Fact q.Prime] {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭 ∈ primesOf (𝓞 F) q) :
    q ≤ Ideal.absNorm 𝔭 := by
  have h2 : 2 ≤ Ideal.absNorm 𝔭 := two_le_absNorm_of_mem h𝔭
  have hdvd_ideal : 𝔭 ∣ Ideal.span {(q : 𝓞 F)} := ((mem_primesOf hq.out.one_le).1 h𝔭).2
  have hdvd_norm : Ideal.absNorm 𝔭 ∣ q ^ Module.finrank ℚ F := by
    have h := map_dvd Ideal.absNorm hdvd_ideal
    rwa [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at h
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Ideal.absNorm 𝔭 ≠ 1)
  have hrq : r = q :=
    (Nat.prime_dvd_prime_iff_eq hr_prime hq.out).1 (hr_prime.dvd_of_dvd_pow (hr_dvd.trans hdvd_norm))
  rw [← hrq]
  exact Nat.le_of_dvd (by omega) hr_dvd

private theorem scalar_card_primesOf_le {F : Type} [Field F] [NumberField F]
    {q : ℕ} [hq : Fact q.Prime] :
    #(primesOf (𝓞 F) q) ≤ Module.finrank ℚ F := by
  have hne : Ideal.span {(q : 𝓞 F)} ≠ ⊥ := span_natCast_ne_bot hq.out.one_le
  have hprod_dvd_ideal : ∏ 𝔭 ∈ primesOf (𝓞 F) q, 𝔭 ∣ Ideal.span {(q : 𝓞 F)} := by
    have hle : (primesOf (𝓞 F) q).val ≤ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(q : 𝓞 F)}) :=
      Multiset.dedup_le _
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    exact (Multiset.prod_dvd_prod_of_le hle).trans (Ideal.prod_normalizedFactors_eq_self hne).dvd
  have hprod_dvd_norm : ∏ 𝔭 ∈ primesOf (𝓞 F) q, Ideal.absNorm 𝔭 ∣ q ^ Module.finrank ℚ F := by
    have h := map_dvd Ideal.absNorm hprod_dvd_ideal
    rwa [map_prod, Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at h
  have hle_pow : q ^ #(primesOf (𝓞 F) q) ≤ q ^ Module.finrank ℚ F := by
    calc q ^ #(primesOf (𝓞 F) q)
        = ∏ _𝔭 ∈ primesOf (𝓞 F) q, q := (Finset.prod_const q).symm
      _ ≤ ∏ 𝔭 ∈ primesOf (𝓞 F) q, Ideal.absNorm 𝔭 :=
          Finset.prod_le_prod fun 𝔭 h𝔭 => scalar_prime_le_absNorm h𝔭
      _ ≤ q ^ Module.finrank ℚ F :=
          Nat.le_of_dvd (pow_pos hq.out.pos _) hprod_dvd_norm
  exact (Nat.pow_le_pow_iff_right hq.out.one_lt).1 hle_pow

theorem scalar_nonunit_prob_le {F : Type} [Field F] [NumberField F]
    {q : ℕ} [hq : Fact q.Prime] :
    (MLWE.unif (PrimeResidue F q)).real {a | ¬ IsUnit a} ≤
      (Module.finrank ℚ F : ℝ) / q := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hcover : {a : PrimeResidue F q | ¬ IsUnit a} ⊆
      ⋃ 𝔭 ∈ primesOf (𝓞 F) q, (𝔭.map (primeReduce F q) : Set (PrimeResidue F q)) := by
    intro a ha
    obtain ⟨M, hM, haM⟩ := exists_max_ideal_of_mem_nonunits ha
    let 𝔭 : Ideal (𝓞 F) := M.comap (primeReduce F q)
    have h𝔭_mem : 𝔭 ∈ primesOf (𝓞 F) q := by
      rw [mem_primesOf hq.out.one_le]
      refine ⟨inferInstance, Ideal.dvd_iff_le.2 ?_⟩
      rw [← Ideal.mk_ker (I := Ideal.span {(q : 𝓞 F)})]
      exact Ideal.ker_le_comap (primeReduce F q)
    refine Set.mem_biUnion h𝔭_mem ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.mem_map_of_mem (primeReduce F q) haM
  have hterm : ∀ 𝔭 ∈ primesOf (𝓞 F) q,
      (MLWE.unif (PrimeResidue F q)).real (𝔭.map (primeReduce F q) : Set (PrimeResidue F q)) ≤
        (q : ℝ)⁻¹ := by
    intro 𝔭 h𝔭
    have hle : Ideal.span {(q : 𝓞 F)} ≤ 𝔭 := Ideal.dvd_iff_le.1 ((mem_primesOf hq.out.one_le).1 h𝔭).2
    have hcard := scalar_prime_card_mul_absNorm q hle
    have hnorm_ge : (q : ℝ) ≤ (Ideal.absNorm 𝔭 : ℝ) := by
      exact_mod_cast scalar_prime_le_absNorm h𝔭
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.out.pos
    have hnorm_pos : (0 : ℝ) < Ideal.absNorm 𝔭 := hq_pos.trans_le hnorm_ge
    rw [MLWE.unif_real, scalarResidue_card (F := F) q, Nat.cast_pow]
    have hcardR : (Nat.card (𝔭.map (primeReduce F q) : Set (PrimeResidue F q)) : ℝ) * (Ideal.absNorm 𝔭 : ℝ) =
        (q : ℝ) ^ Module.finrank ℚ F := by
      exact_mod_cast hcard
    have hdiv : (Nat.card (𝔭.map (primeReduce F q) : Set (PrimeResidue F q)) : ℝ) / (q : ℝ) ^ Module.finrank ℚ F =
        (Ideal.absNorm 𝔭 : ℝ)⁻¹ := by
      rw [← hcardR, div_mul_eq_div_div, div_self (by positivity), one_div]
    rw [hdiv]
    exact inv_anti₀ hq_pos hnorm_ge
  calc (MLWE.unif (PrimeResidue F q)).real {a | ¬ IsUnit a}
      ≤ (MLWE.unif (PrimeResidue F q)).real
          (⋃ 𝔭 ∈ primesOf (𝓞 F) q, (𝔭.map (primeReduce F q) : Set (PrimeResidue F q))) :=
        measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ ∑ 𝔭 ∈ primesOf (𝓞 F) q,
          (MLWE.unif (PrimeResidue F q)).real (𝔭.map (primeReduce F q) : Set (PrimeResidue F q)) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _𝔭 ∈ primesOf (𝓞 F) q, (q : ℝ)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = (#(primesOf (𝓞 F) q) : ℝ) / q := by
        rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ (Module.finrank ℚ F : ℝ) / q := by
        gcongr
        exact_mod_cast scalar_card_primesOf_le (F := F) (q := q)

theorem scalar_pair_nonunit_prob_le {F : Type} [Field F] [NumberField F]
    {q : ℕ} [hq : Fact q.Prime]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a₁ a₂ : Ω → PrimeResidue F q}
    (hLaw : HasLaw (fun ω => (a₁ ω, a₂ ω))
      (MLWE.unif (PrimeResidue F q × PrimeResidue F q)) μ) :
    μ {ω | ¬ IsUnit (a₁ ω)} ≤ ENNReal.ofReal ((Module.finrank ℚ F : ℝ) / q) := by
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hfst : HasLaw (Prod.fst : PrimeResidue F q × PrimeResidue F q → PrimeResidue F q)
      (MLWE.unif (PrimeResidue F q)) (MLWE.unif (PrimeResidue F q × PrimeResidue F q)) :=
    MLWE.hasLaw_unif_of_surjective (AddMonoidHom.fst (PrimeResidue F q) (PrimeResidue F q))
      Prod.fst_surjective
  have hLaw₁ : HasLaw a₁ (MLWE.unif (PrimeResidue F q)) μ := hfst.comp hLaw
  have hmeas : μ {ω | ¬ IsUnit (a₁ ω)} = (MLWE.unif (PrimeResidue F q)) {a | ¬ IsUnit a} := by
    have hpre : {ω | ¬ IsUnit (a₁ ω)} = a₁ ⁻¹' {a | ¬ IsUnit a} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hLaw₁.aemeasurable .of_discrete, hLaw₁.map_eq]
  rw [hmeas, ← MeasureTheory.ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (scalar_nonunit_prob_le (F := F) (q := q))

/-! ## Conditional uniformity of `A = a₂ * a₁⁻¹` given `IsUnit a₁` -/

open scoped Classical in
noncomputable def scalarRatio {R : Type} [CommRing R] (a₁ a₂ : R) : R :=
  if h : IsUnit a₁ then a₂ * ((h.unit⁻¹ : Rˣ) : R) else 0

private theorem unif_apply_eq_natCard_div {α : Type} [Finite α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (S : Set α) :
    (MLWE.unif α) S = (Nat.card S : ℝ≥0∞) / (Nat.card α : ℝ≥0∞) := by
  rw [MLWE.unif, uniformOn, cond_apply .of_discrete,
    Measure.count_apply .of_discrete, Measure.count_apply .of_discrete,
    Set.univ_inter, div_eq_mul_inv, mul_comm]
  congr 1
  · rw [← Set.coe_ncard_eq_encard, ← Nat.card_coe_set_eq, ENat.toENNReal_coe]
  · congr 1
    rw [← Set.coe_ncard_eq_encard, Set.ncard_univ, ENat.toENNReal_coe]

theorem scalar_ratio_cond_uniform {R : Type} [CommRing R] [Finite R] [Nonempty R]
    [MeasurableSpace R] [DiscreteMeasurableSpace R]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a₁ a₂ : Ω → R}
    (hLaw : HasLaw (fun ω => (a₁ ω, a₂ ω)) (MLWE.unif (R × R)) μ)
    (E : Set R) :
    μ ({ω | IsUnit (a₁ ω)} ∩ {ω | scalarRatio (a₁ ω) (a₂ ω) ∈ E}) =
      μ {ω | IsUnit (a₁ ω)} * (MLWE.unif R) E := by
  let S₁ : Set (R × R) := {p | IsUnit p.1 ∧ scalarRatio p.1 p.2 ∈ E}
  let S₂ : Set (R × R) := {p | IsUnit p.1}
  have h₁ : μ ({ω | IsUnit (a₁ ω)} ∩ {ω | scalarRatio (a₁ ω) (a₂ ω) ∈ E}) =
      (MLWE.unif (R × R)) S₁ := by
    have hpre : ({ω | IsUnit (a₁ ω)} ∩ {ω | scalarRatio (a₁ ω) (a₂ ω) ∈ E}) =
        (fun ω => (a₁ ω, a₂ ω)) ⁻¹' S₁ := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hLaw.aemeasurable .of_discrete, hLaw.map_eq]
  have h₂ : μ {ω | IsUnit (a₁ ω)} = (MLWE.unif (R × R)) S₂ := by
    have hpre : {ω | IsUnit (a₁ ω)} = (fun ω => (a₁ ω, a₂ ω)) ⁻¹' S₂ := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hLaw.aemeasurable .of_discrete, hLaw.map_eq]
  rw [h₁, h₂, unif_apply_eq_natCard_div, unif_apply_eq_natCard_div, unif_apply_eq_natCard_div]
  let U : Set R := {x : R | IsUnit x}
  let e₁ : ↥S₁ ≃ ↥U × ↥E :=
    { toFun := fun ⟨⟨x, y⟩, ⟨hx, hy⟩⟩ => (⟨x, hx⟩, ⟨scalarRatio x y, hy⟩)
      invFun := fun ⟨⟨x, hx⟩, ⟨z, hz⟩⟩ =>
        ⟨(x, z * (hx.unit : R)), ⟨hx, by
          simp only [scalarRatio, show IsUnit x from hx, ↓reduceDIte, mul_assoc, Units.mul_inv, mul_one]
          exact hz⟩⟩
      left_inv := fun ⟨⟨x, y⟩, ⟨hx, _⟩⟩ => by
        ext
        · rfl
        · simp only [scalarRatio, hx, ↓reduceDIte, mul_assoc, Units.inv_mul, mul_one]
      right_inv := fun ⟨⟨x, hx⟩, ⟨z, _⟩⟩ => by
        ext
        · rfl
        · simp only [scalarRatio, show IsUnit x from hx, ↓reduceDIte, mul_assoc, Units.mul_inv, mul_one] }
  let e₂ : ↥S₂ ≃ ↥U × R :=
    { toFun := fun ⟨⟨x, y⟩, hx⟩ => (⟨x, hx⟩, y)
      invFun := fun ⟨⟨x, hx⟩, y⟩ => ⟨(x, y), hx⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hc₁ : Nat.card S₁ = Nat.card U * Nat.card E := by
    rw [Nat.card_congr e₁, Nat.card_prod]
  have hc₂ : Nat.card S₂ = Nat.card U * Nat.card R := by
    rw [Nat.card_congr e₂, Nat.card_prod]
  have hcR : Nat.card (R × R) = Nat.card R * Nat.card R := Nat.card_prod R R
  have hR_ne_zero : (Nat.card R : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := R)).ne'
  have hR_ne_top : (Nat.card R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hc₁, hc₂, hcR]
  push_cast
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (.inl hR_ne_zero) (.inl hR_ne_top)]
  calc (Nat.card U : ℝ≥0∞) * (Nat.card E : ℝ≥0∞) * ((Nat.card R : ℝ≥0∞)⁻¹ * (Nat.card R : ℝ≥0∞)⁻¹)
      = (Nat.card U : ℝ≥0∞) * 1 * ((Nat.card R : ℝ≥0∞)⁻¹ * (Nat.card R : ℝ≥0∞)⁻¹) * (Nat.card E : ℝ≥0∞) := by
          ring
    _ = (Nat.card U : ℝ≥0∞) * ((Nat.card R : ℝ≥0∞) * (Nat.card R : ℝ≥0∞)⁻¹) *
          ((Nat.card R : ℝ≥0∞)⁻¹ * (Nat.card R : ℝ≥0∞)⁻¹) * (Nat.card E : ℝ≥0∞) := by
          rw [ENNReal.mul_inv_cancel hR_ne_zero hR_ne_top]
    _ = (Nat.card U : ℝ≥0∞) * (Nat.card R : ℝ≥0∞) * ((Nat.card R : ℝ≥0∞)⁻¹ * (Nat.card R : ℝ≥0∞)⁻¹) *
          ((Nat.card E : ℝ≥0∞) * (Nat.card R : ℝ≥0∞)⁻¹) := by
          ring

/-! ## Theorem 1 & Corollary 3 arithmetic bounds -/

theorem theorem1_param_checks {m n H q : ℕ}
    (hm : 2 ≤ m) (hn1 : 1 ≤ n) (hnm : n ≤ m) (hH : 1 ≤ H)
    (hq : 2 ^ 20 * m ^ 4 * H ^ 2 ≤ q) :
    let w : ℝ := Real.sqrt (2 * ((n : ℝ) * m * H) ^ 2)
    (0 < w ∧ w ^ 2 = 2 * ((n : ℝ) * m * H) ^ 2) ∧
    (n + 1 ≤ q) ∧
    (2 * (20 * (m : ℝ)) ^ 2 ≤ Real.sqrt q) ∧
    (2 * w ≤ Real.exp (-Real.log 256) * Real.sqrt q) ∧
    ((n : ℝ) / q < 1 / 64 ∧ 63 / 64 ≤ 1 - (n : ℝ) / q) ∧
    ((9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * Real.exp (-Real.log 256 * n) < 1 / 16) ∧
    ((945 / 2048 : ℝ) < (15 / 32 : ℝ) * (1 - (n : ℝ) / q)) := by
  intro w
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hqR : (2 : ℝ) ^ 20 * (m : ℝ) ^ 4 * (H : ℝ) ^ 2 ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hqR
  have hw_arg_pos : (0 : ℝ) < 2 * ((n : ℝ) * m * H) ^ 2 := by positivity
  have hw_pos : 0 < w := Real.sqrt_pos.2 hw_arg_pos
  have hw_sq : w ^ 2 = 2 * ((n : ℝ) * m * H) ^ 2 := Real.sq_sqrt hw_arg_pos.le
  have h1 : 0 < w ∧ w ^ 2 = 2 * ((n : ℝ) * m * H) ^ 2 := ⟨hw_pos, hw_sq⟩
  have h2 : n + 1 ≤ q := by
    have hm4 : m ≤ m ^ 4 := Nat.le_self_pow (by omega) m
    have hH2 : 1 ≤ H ^ 2 := Nat.one_le_pow 2 H (by omega)
    have h1' : 2 ^ 20 * m ≤ 2 ^ 20 * m ^ 4 * H ^ 2 := by nlinarith
    omega
  have h3 : 2 * (20 * (m : ℝ)) ^ 2 ≤ Real.sqrt q := by
    refine Real.le_sqrt_of_sq_le ?_
    have hH2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
    have hm4_nonneg : (0 : ℝ) ≤ (m : ℝ) ^ 4 := by positivity
    calc (2 * (20 * (m : ℝ)) ^ 2) ^ 2
        = 640000 * (m : ℝ) ^ 4 := by ring
      _ ≤ 2 ^ 20 * (m : ℝ) ^ 4 := by nlinarith
      _ ≤ 2 ^ 20 * (m : ℝ) ^ 4 * (H : ℝ) ^ 2 := by nlinarith
      _ ≤ q := hqR
  have hexp256 : Real.exp (-Real.log 256) = (256 : ℝ)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
  have h4 : 2 * w ≤ Real.exp (-Real.log 256) * Real.sqrt q := by
    rw [hexp256]
    have h512 : 512 * w ≤ Real.sqrt q := by
      refine Real.le_sqrt_of_sq_le ?_
      have hnm2 : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
      have hH2_nonneg : (0 : ℝ) ≤ (H : ℝ) ^ 2 := by positivity
      calc (512 * w) ^ 2
          = 512 ^ 2 * w ^ 2 := by ring
        _ = 2 ^ 19 * (n : ℝ) ^ 2 * (m : ℝ) ^ 2 * (H : ℝ) ^ 2 := by rw [hw_sq]; ring
        _ ≤ 2 ^ 19 * (m : ℝ) ^ 2 * (m : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
            gcongr
        _ = 2 ^ 19 * (m : ℝ) ^ 4 * (H : ℝ) ^ 2 := by ring
        _ ≤ 2 ^ 20 * (m : ℝ) ^ 4 * (H : ℝ) ^ 2 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ m by positivity) 4]
        _ ≤ q := hqR
    linarith
  have h5a : (n : ℝ) / q < 1 / 64 := by
    rw [div_lt_div_iff₀ hq_pos (by norm_num)]
    have hm4 : (m : ℝ) ≤ (m : ℝ) ^ 4 := by exact_mod_cast Nat.le_self_pow (by omega) m
    have hH2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
    have hq_big : (2 : ℝ) ^ 20 * m ≤ q := by nlinarith
    nlinarith
  have h5 : (n : ℝ) / q < 1 / 64 ∧ 63 / 64 ≤ 1 - (n : ℝ) / q := ⟨h5a, by linarith⟩
  have h6 : (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * Real.exp (-Real.log 256 * n) < 1 / 16 := by
    have hexp_n : Real.exp (-Real.log 256 * (n : ℝ)) ≤ (256 : ℝ)⁻¹ := by
      have hmul : -Real.log 256 * (n : ℝ) = (n : ℕ) * (-Real.log 256) := by ring
      rw [hmul, Real.exp_nat_mul, hexp256]
      calc ((256 : ℝ)⁻¹) ^ n ≤ ((256 : ℝ)⁻¹) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) (by norm_num) hn1
        _ = (256 : ℝ)⁻¹ := pow_one _
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpos : (0 : ℝ) < 2 * Real.exp 1 + 1 := by positivity
    calc (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * Real.exp (-Real.log 256 * n)
        ≤ (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * (256 : ℝ)⁻¹ := by gcongr
      _ < (9 / 4 : ℝ) * (2 * 3 + 1) * (256 : ℝ)⁻¹ := by nlinarith
      _ < 1 / 16 := by norm_num
  have h7 : (945 / 2048 : ℝ) < (15 / 32 : ℝ) * (1 - (n : ℝ) / q) := by linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem theorem1_prob_gt {m n H q : ℕ}
    (hm : 2 ≤ m) (hn1 : 1 ≤ n) (hnm : n ≤ m) (hH : 1 ≤ H)
    (hq : 2 ^ 20 * m ^ 4 * H ^ 2 ≤ q) :
    (945 / 2048 : ℝ) < (15 / 32 : ℝ) * (1 - (n : ℝ) / q) :=
  (theorem1_param_checks hm hn1 hnm hH hq).2.2.2.2.2.2

theorem corollary3_prob_bound :
    ((63 / 64 : ℝ≥0∞) * (15 / 16) * (9 / 16)) = 8505 / 16384 ∧
      (1 / 2 : ℝ) < 8505 / 16384 := by
  refine ⟨?_, by norm_num⟩
  have h1 : (63 / 64 : ℝ≥0∞) = ENNReal.ofReal (63 / 64) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h2 : (15 / 16 : ℝ≥0∞) = ENNReal.ofReal (15 / 16) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h3 : (9 / 16 : ℝ≥0∞) = ENNReal.ofReal (9 / 16) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h4 : (8505 / 16384 : ℝ≥0∞) = ENNReal.ofReal (8505 / 16384) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h1, h2, h3, h4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem corollary3_prob_gt :
    (1 / 2 : ℝ≥0∞) < (63 / 64 : ℝ≥0∞) * (15 / 16) * (9 / 16) := by
  rw [corollary3_prob_bound.1]
  have h1 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h2 : (8505 / 16384 : ℝ≥0∞) = ENNReal.ofReal (8505 / 16384) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [h1, h2]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 corollary3_prob_bound.2

/-! ## Corollary 2 & certified two-phase probability combination -/

theorem corollary2_repetition_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {G : Set Ω} (hG : MeasurableSet G)
    {p : ℝ≥0∞} (hp : p ≤ μ G) {j : ℕ} (_hj : 1 ≤ j)
    {success : Ω → ℝ} (hsucc : ∀ x ∈ G, 1 - (1 / 2 : ℝ) ^ j ≤ success x) :
    p * ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ j) ≤
      ∫⁻ x, ENNReal.ofReal (success x) ∂μ := by
  calc p * ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ j)
      ≤ μ G * ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ j) := by gcongr
    _ = ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ j) * μ G := mul_comm _ _
    _ = ∫⁻ x, G.indicator (fun _ => ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ j)) x ∂μ :=
        (lintegral_indicator_const hG _).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (success x) ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ G
        · simp only [Set.indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal (hsucc x hx)
        · simp only [Set.indicator_of_notMem hx, zero_le]

theorem certified_twoPhase_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U G : Set Ω} (hU : MeasurableSet U) (hG : MeasurableSet G)
    {εnf εlat : ℝ≥0∞} (hU_compl : μ Uᶜ ≤ εnf) (hUG : μ (U \ G) ≤ μ U * εlat)
    {c : ℝ} (_hc : 0 ≤ c) {success : Ω → ℝ} (hsucc : ∀ x ∈ U ∩ G, c ≤ success x) :
    ENNReal.ofReal c * (1 - εnf) * (1 - εlat) ≤
      ∫⁻ x, ENNReal.ofReal (success x) ∂μ := by
  have h1 : 1 - εnf ≤ μ U := by
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ U + μ Uᶜ := (measure_add_measure_compl hU).symm
      _ ≤ μ U + εnf := by gcongr
  have h2 : μ U * (1 - εlat) ≤ μ (U ∩ G) := by
    rw [ENNReal.mul_sub (fun _ _ => measure_ne_top μ U), mul_one, tsub_le_iff_right]
    calc μ U = μ (U ∩ G) + μ (U \ G) := (measure_inter_add_sdiff U hG).symm
      _ ≤ μ (U ∩ G) + μ U * εlat := by gcongr
  have h3 : (1 - εnf) * (1 - εlat) ≤ μ (U ∩ G) :=
    le_trans (by gcongr) h2
  calc ENNReal.ofReal c * (1 - εnf) * (1 - εlat)
      = ENNReal.ofReal c * ((1 - εnf) * (1 - εlat)) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal c * μ (U ∩ G) := by gcongr
    _ = ∫⁻ x, (U ∩ G).indicator (fun _ => ENNReal.ofReal c) x ∂μ :=
        (lintegral_indicator_const (hU.inter hG) _).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (success x) ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ U ∩ G
        · simp only [Set.indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal (hsucc x hx)
        · simp only [Set.indicator_of_notMem hx, zero_le]

end PrimeFiltration
