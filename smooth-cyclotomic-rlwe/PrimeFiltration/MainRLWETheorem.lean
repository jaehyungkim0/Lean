import PrimeFiltration.ScalarModuleIsolation
import PrimeFiltration.ScalarPublicConcentration
import PrimeFiltration.ScalarSampleProbability
import PrimeFiltration.OneFiltrationScalarInput
import PrimeFiltration.RecoveryWrittenTheorem
import PrimeFiltration.SmoothTotientBound

namespace PrimeFiltration

open QL QL.P01 NumberField Module Matrix Ideal MeasureTheory ProbabilityTheory Crypto OneField
open scoped ENNReal

/-! ## Helper Lemmas -/

/-- The unit-weight rank-2 scalar public graph lattice `Λ_A` over `F` modulo `q`. -/
noncomputable def scalarPublicLattice {F : Type} [Field F] [NumberField F] {q : ℕ}
    (A : PrimeResidue F q) : HermitianLattice F (Fin 2) ℂ :=
  recoveryGraphLattice (fun (_ : Fin 1) (_ : Fin 1) => A)
    (finSumFinEquiv (m := 1) (n := 1)).symm
    (recoveryWeightMetric ![1, 1] (fun j => by fin_cases j <;> norm_num))

/-- Any `RLWEOriginalScalar` whose errors lie in the coordinate box `InErrorBox β I.H`
for a small integral basis `β` satisfies `I.toRecoveryOriginalScalar.RecoveryPromise`. -/
theorem rlweOriginalScalar_recoveryPromise (I : RLWEOriginalScalar)
    (β : Basis (Fin (Module.finrank ℚ I.F)) ℤ (𝓞 I.F))
    (hβ : ∀ i (σ : I.F →+* ℂ), ‖σ (β i : I.F)‖ ≤ I.m)
    (herr : InErrorBox β I.H I.e₁ ∧ InErrorBox β I.H I.e₂) :
    I.toRecoveryOriginalScalar.RecoveryPromise := by
  let R := I.toRecoveryOriginalScalar
  let w : ℝ := Real.sqrt (2 * ((Module.finrank ℚ I.F : ℝ) * I.m * I.H) ^ 2)
  have hdeg : 0 < Module.finrank ℚ I.F := Module.finrank_pos
  have hm : 0 < I.m := by have := I.large; omega
  have hH : 0 < I.H := by have := I.hH; omega
  have hw_arg_pos : (0 : ℝ) < 2 * ((Module.finrank ℚ I.F : ℝ) * I.m * I.H) ^ 2 := by positivity
  have hw : 0 < w := Real.sqrt_pos.2 hw_arg_pos
  have hwSq : (R.wh : ℝ) = w ^ 2 := by
    rw [Real.sq_sqrt hw_arg_pos.le]
    change (((2 * (Module.finrank ℚ I.F * I.m * I.H) ^ 2 : ℕ) : ℚ) : ℝ) = _
    push_cast
    rfl
  refine ⟨w, hw, hwSq, fun (t : 𝓞 I.F) ht => ?_⟩
  change primeReduce I.F I.q I.a₁ * primeReduce I.F I.q t = 1 at ht
  have hve : ∀ σ : I.F →+* ℂ,
      ‖σ (I.e₁ : I.F)‖ ≤ (Module.finrank ℚ I.F : ℝ) * I.m * I.H ∧
      ‖σ (I.e₂ : I.F)‖ ≤ (Module.finrank ℚ I.F : ℝ) * I.m * I.H := fun σ =>
    ⟨inErrorBox_embedding_norm_le (Nat.cast_nonneg I.m) hβ herr.1 σ,
     inErrorBox_embedding_norm_le (Nat.cast_nonneg I.m) hβ herr.2 σ⟩
  have hratio : R.plantedRatio t w ≤ 2 * w :=
    (scalarLine_plantedRatio_le hw R.hh hwSq (Real.sq_sqrt hw_arg_pos.le).ge hve).2
  refine ⟨hratio, fun hsep => ?_⟩
  have hq : I.q ≠ 0 := by have := I.modulus; omega
  have hsample : primeReduce I.F I.q I.e₂ -
      primeReduce I.F I.q (I.a₂ * t) * primeReduce I.F I.q I.e₁ =
      primeReduce I.F I.q (I.u₂ - (I.a₂ * t) * I.u₁) := by
    simp only [map_sub, map_mul, I.first, I.second]
    have hta : primeReduce I.F I.q I.a₂ * primeReduce I.F I.q t *
        (primeReduce I.F I.q I.a₁ * I.secret) =
        primeReduce I.F I.q I.a₂ * I.secret := by
      calc primeReduce I.F I.q I.a₂ * primeReduce I.F I.q t *
              (primeReduce I.F I.q I.a₁ * I.secret)
          = primeReduce I.F I.q I.a₂ *
              (primeReduce I.F I.q I.a₁ * primeReduce I.F I.q t) * I.secret := by ring
        _ = primeReduce I.F I.q I.a₂ * 1 * I.secret := by rw [ht]
        _ = primeReduce I.F I.q I.a₂ * I.secret := by ring
    calc primeReduce I.F I.q I.e₂ -
            primeReduce I.F I.q I.a₂ * primeReduce I.F I.q t * primeReduce I.F I.q I.e₁
        = primeReduce I.F I.q I.a₂ * I.secret + primeReduce I.F I.q I.e₂ -
            (primeReduce I.F I.q I.a₂ * I.secret +
              primeReduce I.F I.q I.a₂ * primeReduce I.F I.q t * primeReduce I.F I.q I.e₁) := by
          ring
      _ = primeReduce I.F I.q I.a₂ * I.secret + primeReduce I.F I.q I.e₂ -
            (primeReduce I.F I.q I.a₂ * primeReduce I.F I.q t *
                (primeReduce I.F I.q I.a₁ * I.secret) +
              primeReduce I.F I.q I.a₂ * primeReduce I.F I.q t * primeReduce I.F I.q I.e₁) := by
          rw [hta]
      _ = primeReduce I.F I.q I.a₂ * I.secret + primeReduce I.F I.q I.e₂ -
            primeReduce I.F I.q I.a₂ * primeReduce I.F I.q t *
              (primeReduce I.F I.q I.a₁ * I.secret + primeReduce I.F I.q I.e₁) := by
          ring
  have haug_mat : Matrix.map (fun (_ : Fin 1) (j : Fin 2) => ![I.a₂ * t, I.u₂ - (I.a₂ * t) * I.u₁] j)
        (primeReduce I.F I.q) =
      fun (_ : Fin 1) (j : Fin 2) =>
        ![primeReduce I.F I.q (I.a₂ * t), primeReduce I.F I.q (I.u₂ - (I.a₂ * t) * I.u₁)] j := by
    ext i j
    fin_cases j <;> rfl
  have hhom_mat : Matrix.map (fun (_ : Fin 1) (_ : Fin 1) => I.a₂ * t) (primeReduce I.F I.q) =
      fun (_ : Fin 1) (_ : Fin 1) => primeReduce I.F I.q (I.a₂ * t) := rfl
  have hiso := scalarModuleIsolation hq
    (primeReduce I.F I.q (I.a₂ * t)) (primeReduce I.F I.q (I.u₂ - (I.a₂ * t) * I.u₁))
    R.wx R.wh R.wy R.hx R.hh R.hy w hw hwSq I.e₁ I.e₂ hsample
  have haug_eq : R.augmented t = recoveryGraphLattice
      (fun (_ : Fin 1) (j : Fin 2) =>
        ![primeReduce I.F I.q (I.a₂ * t), primeReduce I.F I.q (I.u₂ - (I.a₂ * t) * I.u₁)] j)
      (finSumFinEquiv (m := 2) (n := 1)).symm
      (recoveryWeightMetric ![R.wx, R.wh, R.wy] (fun i => by fin_cases i <;> [exact R.hx; exact R.hh; exact R.hy])) := by
    unfold RecoveryOriginalScalar.augmented
    change recoveryGraphLattice
      (Matrix.map (fun (_ : Fin 1) (j : Fin 2) => ![I.a₂ * t, I.u₂ - (I.a₂ * t) * I.u₁] j)
        (primeReduce I.F I.q)) _ _ = _
    rw [haug_mat]
    rfl
  have hhom_eq : R.homogeneous t = recoveryGraphLattice
      (fun (_ : Fin 1) (_ : Fin 1) => primeReduce I.F I.q (I.a₂ * t))
      (finSumFinEquiv (m := 1) (n := 1)).symm
      (recoveryWeightMetric ![R.wx, R.wy] (fun i => by fin_cases i <;> [exact R.hx; exact R.hy])) := by
    unfold RecoveryOriginalScalar.homogeneous
    change recoveryGraphLattice
      (Matrix.map (fun (_ : Fin 1) (_ : Fin 1) => I.a₂ * t) (primeReduce I.F I.q)) _ _ = _
    rw [hhom_mat]
    rfl
  rw [haug_eq]
  dsimp only [RecoveryOriginalScalar.plantedRatio] at hsep
  rw [haug_eq, hhom_eq] at hsep
  exact (hiso hsep).2

/-- A `RecoveryPromise` combined with `Certifiable` yields `I.Isolated`. -/
theorem rlweOriginalScalar_isolated_of_certifiable (I : RLWEOriginalScalar)
    (promise : I.toRecoveryOriginalScalar.RecoveryPromise)
    (cert : I.toRecoveryOriginalScalar.Certifiable) :
    I.Isolated := by
  obtain ⟨w, hw, hwSq, hprom⟩ := promise
  obtain ⟨w', hw', hw'Sq, hunit, hdet⟩ := cert
  have hweq : w = w' := (sq_eq_sq₀ hw.le hw'.le).mp (hwSq.symm.trans hw'Sq)
  subst hweq
  have hunit' : IsUnit (primeReduce I.F I.q I.a₁) := hunit
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective ((hunit'.unit⁻¹ : (PrimeResidue I.F I.q)ˣ) : PrimeResidue I.F I.q)
  refine ⟨t, ?_, fun t' ht' => ?_⟩
  · change primeReduce I.F I.q I.a₁ * primeReduce I.F I.q t = 1
    rw [ht]
    have hmul : (hunit'.unit : PrimeResidue I.F I.q) * ((hunit'.unit⁻¹ : (PrimeResidue I.F I.q)ˣ) : PrimeResidue I.F I.q) = 1 :=
      Units.mul_inv hunit'.unit
    rwa [hunit'.unit_spec] at hmul
  · obtain ⟨hpr, hiso⟩ := hprom t' ht'
    exact hiso (hpr.trans_lt (hdet t' ht'))

/-- If `a₁` is a unit modulo `q` and the public lattice at `scalarRatio (a₁ mod q) (a₂ mod q)`
has minimum normalized determinant strictly exceeding `2 * w`, then `I.toRecoveryOriginalScalar`
is `Certifiable`. -/
theorem rlweOriginalScalar_certifiable_of_ratio (I : RLWEOriginalScalar)
    (hunit : IsUnit (primeReduce I.F I.q I.a₁))
    (hdet : 2 * Real.sqrt (2 * ((Module.finrank ℚ I.F : ℝ) * I.m * I.H) ^ 2) <
      recoveryDeterminant (scalarPublicLattice
        (scalarRatio (primeReduce I.F I.q I.a₁) (primeReduce I.F I.q I.a₂)))) :
    I.toRecoveryOriginalScalar.Certifiable := by
  let w : ℝ := Real.sqrt (2 * ((Module.finrank ℚ I.F : ℝ) * I.m * I.H) ^ 2)
  have hdeg : 0 < Module.finrank ℚ I.F := Module.finrank_pos
  have hm : 0 < I.m := by have := I.large; omega
  have hH : 0 < I.H := by have := I.hH; omega
  have hw_arg_pos : (0 : ℝ) < 2 * ((Module.finrank ℚ I.F : ℝ) * I.m * I.H) ^ 2 := by positivity
  have hw : 0 < w := Real.sqrt_pos.2 hw_arg_pos
  have hwSq : (I.toRecoveryOriginalScalar.wh : ℝ) = w ^ 2 := by
    rw [Real.sq_sqrt hw_arg_pos.le]
    change (((2 * (Module.finrank ℚ I.F * I.m * I.H) ^ 2 : ℕ) : ℚ) : ℝ) = _
    push_cast
    rfl
  refine ⟨w, hw, hwSq, hunit, fun (t : 𝓞 I.F) ht => ?_⟩
  change primeReduce I.F I.q I.a₁ * primeReduce I.F I.q t = 1 at ht
  have ht_eq : primeReduce I.F I.q t = ((hunit.unit⁻¹ : (PrimeResidue I.F I.q)ˣ) : PrimeResidue I.F I.q) := by
    calc primeReduce I.F I.q t
        = 1 * primeReduce I.F I.q t := (one_mul _).symm
      _ = (((hunit.unit⁻¹ : (PrimeResidue I.F I.q)ˣ) : PrimeResidue I.F I.q) *
            (hunit.unit : PrimeResidue I.F I.q)) * primeReduce I.F I.q t := by
          rw [Units.inv_mul]
      _ = ((hunit.unit⁻¹ : (PrimeResidue I.F I.q)ˣ) : PrimeResidue I.F I.q) *
            (primeReduce I.F I.q I.a₁ * primeReduce I.F I.q t) := by
          rw [hunit.unit_spec, mul_assoc]
      _ = ((hunit.unit⁻¹ : (PrimeResidue I.F I.q)ˣ) : PrimeResidue I.F I.q) := by
          rw [ht, mul_one]
  have hratio_eq : primeReduce I.F I.q (I.a₂ * t) =
      scalarRatio (primeReduce I.F I.q I.a₁) (primeReduce I.F I.q I.a₂) := by
    rw [map_mul, ht_eq, scalarRatio, dite_eq_left hunit]
  have hhom_eq : I.toRecoveryOriginalScalar.homogeneous t =
      scalarPublicLattice (scalarRatio (primeReduce I.F I.q I.a₁) (primeReduce I.F I.q I.a₂)) := by
    unfold RecoveryOriginalScalar.homogeneous scalarPublicLattice
    have hmat : Matrix.map (fun (_ : Fin 1) (_ : Fin 1) => I.a₂ * t) (primeReduce I.F I.q) =
        fun (_ : Fin 1) (_ : Fin 1) =>
          scalarRatio (primeReduce I.F I.q I.a₁) (primeReduce I.F I.q I.a₂) := by
      ext i j
      exact hratio_eq
    change recoveryGraphLattice
      (Matrix.map (fun (_ : Fin 1) (_ : Fin 1) => I.a₂ * t) (primeReduce I.F I.q)) _ _ = _
    rw [hmat]
    rfl
  rw [hhom_eq]
  exact hdet

/-- Degree of a cyclotomic subfield is bounded by the conductor `m`. -/
private theorem cyclotomicFixedField_finrank_le {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (gs : List (ZMod m)ˣ) :
    Module.finrank ℚ (cyclotomicFixedField K gs) ≤ m := by
  have hdvd : Module.finrank ℚ (cyclotomicFixedField K gs) ∣ Module.finrank ℚ K :=
    ⟨Module.finrank (cyclotomicFixedField K gs) K,
      (Module.finrank_mul_finrank ℚ (cyclotomicFixedField K gs) K).symm⟩
  rw [IsCyclotomicExtension.Rat.finrank m K] at hdvd
  exact (Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) hdvd).trans (Nat.totient_le m)

/-- Shared distributional event bounds for Theorem 1 and Corollary 3:
the non-unit event `Uᶜ` has probability at most `n / q`, and the bad-lattice event
`U \ G` has probability at most `μ U * (1 / 16)`. -/
theorem rlwe_good_event_bounds
    {m H q : ℕ} [NeZero m] [hq : Fact q.Prime]
    (hm : 2 ≤ m) (hH : 1 ≤ H) (hq_bound : 2 ^ 20 * m ^ 4 * H ^ 2 ≤ q)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (gs : List (ZMod m)ˣ)
    {Ω : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a₁ a₂ : Ω → 𝓞 (cyclotomicFixedField K gs)}
    (hLaw : HasLaw (fun ω => (primeReduce (cyclotomicFixedField K gs) q (a₁ ω),
        primeReduce (cyclotomicFixedField K gs) q (a₂ ω)))
      (MLWE.unif (PrimeResidue (cyclotomicFixedField K gs) q ×
        PrimeResidue (cyclotomicFixedField K gs) q)) μ) :
    let F := cyclotomicFixedField K gs
    let n := Module.finrank ℚ F
    let w : ℝ := Real.sqrt (2 * ((n : ℝ) * m * H) ^ 2)
    let U : Set Ω := {ω | IsUnit (primeReduce F q (a₁ ω))}
    let G : Set Ω := {ω | 2 * w < recoveryDeterminant (scalarPublicLattice
        (scalarRatio (primeReduce F q (a₁ ω)) (primeReduce F q (a₂ ω))))}
    μ Uᶜ ≤ ENNReal.ofReal ((n : ℝ) / q) ∧
    μ (U \ G) ≤ μ U * (1 / 16 : ℝ≥0∞) := by
  intro F n w U G
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hnm : n ≤ m := cyclotomicFixedField_finrank_le hm gs
  have hchecks := theorem1_param_checks hm hn1 hnm hH hq_bound
  have hq_n : n + 1 ≤ q := hchecks.2.1
  have hq_T : 2 * (20 * (m : ℝ)) ^ 2 ≤ Real.sqrt q := hchecks.2.2.1
  have h2w : 2 * w ≤ Real.exp (-Real.log 256) * Real.sqrt q := hchecks.2.2.2.1
  have hprob : (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * Real.exp (-Real.log 256 * n) < 1 / 16 :=
    hchecks.2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · exact scalar_pair_nonunit_prob_le (F := F) (q := q) hLaw
  · let E : Set (PrimeResidue F q) :=
      {A | recoveryDeterminant (scalarPublicLattice A) ≤ 2 * w}
    have hdiff : U \ G =
        {ω | IsUnit (primeReduce F q (a₁ ω))} ∩
          {ω | scalarRatio (primeReduce F q (a₁ ω)) (primeReduce F q (a₂ ω)) ∈ E} := by
      ext ω
      simp [U, G, E]
    rw [hdiff, scalar_ratio_cond_uniform hLaw E]
    have hE_sub : E ⊆ {A | recoveryDeterminant (scalarPublicLattice A) ≤
        Real.exp (-Real.log 256) * Real.sqrt q} := fun A hA => hA.trans h2w
    have hE_real : (MLWE.unif (PrimeResidue F q)).real E ≤ 1 / 16 := by
      calc (MLWE.unif (PrimeResidue F q)).real E
          ≤ (MLWE.unif (PrimeResidue F q)).real
              {A | recoveryDeterminant (scalarPublicLattice A) ≤
                Real.exp (-Real.log 256) * Real.sqrt q} :=
            measureReal_mono hE_sub (measure_ne_top _ _)
        _ ≤ (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * Real.exp (-Real.log 256 * n) :=
            scalarPublicLattice_concentration hm gs hq_n hq_T (Real.log_pos (by norm_num : (1 : ℝ) < 256))
        _ ≤ 1 / 16 := hprob.le
    have hE_enn : (MLWE.unif (PrimeResidue F q)) E ≤ (1 / 16 : ℝ≥0∞) := by
      rw [← MeasureTheory.ofReal_measureReal (measure_ne_top _ _)]
      have h16 : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [h16]
      exact ENNReal.ofReal_le_ofReal hE_real
    gcongr

private theorem ofReal_fifteen_thirtytwo_mul (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ENNReal.ofReal ((15 / 32 : ℝ) * (1 - x)) =
      ENNReal.ofReal (1 / 2) * (1 - ENNReal.ofReal x) * (1 - 1 / 16) := by
  have hsub1 : (1 - ENNReal.ofReal x : ℝ≥0∞) = ENNReal.ofReal (1 - x) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hx0]
  have hsub2 : (1 - 1 / 16 : ℝ≥0∞) = ENNReal.ofReal (15 / 16) := by
    have h16 : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [h16, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num
  rw [hsub1, hsub2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sub_nonneg.2 hx1))]
  congr 1
  ring

/-! ## Main Exported Theorems -/

/-- **Theorem 1 (Scalar Ring-LWE recovery via one filtration call, ambient `TotientSmooth`)**:
one uniform quantum program achieves worst-case time and qubit bounds
`exp (C * periodSmoothSize m b ^ 2) * (1 + bitSize)^E` on every sample pair `(a₁, a₂, u₁, u₂)`
from a cyclotomic subfield `F = ℚ(ζ_m)^G`, and recovers the secret with overall probability at
least `(15 / 32) * (1 - n / q) > 945 / 2048`. -/
theorem rlweScalarRecovery_theorem1 :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (m b H q : ℕ) [NeZero m] [hq : Fact q.Prime]
        (hm : 2 ≤ m), 2 ≤ b → TotientSmooth m b → (hH : 1 ≤ H) →
        2 ^ 20 * m ^ 4 * H ^ 2 ≤ q →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ),
        let F := cyclotomicFixedField K gs
        let n := Module.finrank ℚ F
        ∀ (β : Basis (Fin n) ℤ (𝓞 F)),
          (∀ i (σ : F →+* ℂ), ‖σ (β i : F)‖ ≤ m) →
        ∀ (s : PrimeResidue F q)
          (Ω : Type) [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (a₁ a₂ u₁ u₂ e₁ e₂ : Ω → 𝓞 F),
          HasLaw (fun ω => (primeReduce F q (a₁ ω), primeReduce F q (a₂ ω)))
            (MLWE.unif (PrimeResidue F q × PrimeResidue F q)) μ →
          ∀ (h₁ : ∀ ω, primeReduce F q (u₁ ω) = primeReduce F q (a₁ ω) * s + primeReduce F q (e₁ ω))
            (h₂ : ∀ ω, primeReduce F q (u₂ ω) = primeReduce F q (a₂ ω) * s + primeReduce F q (e₂ ω)),
          (∀ ω, InErrorBox β H (e₁ ω) ∧ InErrorBox β H (e₂ ω)) →
          let inst (ω : Ω) : RLWEOriginalScalar :=
            ⟨m, hm, K, ζ, root, gs, q, hq.out.two_le,
              a₁ ω, a₂ ω, u₁ ω, u₂ ω, e₁ ω, e₂ ω, s, h₁ ω, h₂ ω, H, hH⟩
          let κ (ω : Ω) := (wordsOf (inst ω).input).length
          let bound (ω : Ω) :=
            Real.exp (C * periodSmoothSize m b ^ 2) * (1 + (bitSize (inst ω).input : ℝ)) ^ E
          ∃ (T W : Ω → ℕ),
            (∀ ω, QubitsOn P [κ ω] (wordsOf (inst ω).input) (bound ω) ∧
              (T ω : ℝ) ≤ bound ω ∧ W ω ≤ T ω ∧
              HaltsOn P [κ ω] (wordsOf (inst ω).input) (T ω)) ∧
            ENNReal.ofReal ((15 / 32 : ℝ) * (1 - (n : ℝ) / q)) ≤
              ∫⁻ ω, ENNReal.ofReal
                (outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
                  (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z)) ∂μ ∧
            (945 / 2048 : ℝ) < (15 / 32 : ℝ) * (1 - (n : ℝ) / q) := by
  obtain ⟨P, E, C, hC, hrun⟩ := rlweOneFiltration_instance_recovery
  refine ⟨P, E, C, hC, ?_⟩
  intro m b H q _ hq hm hb smooth hH hq_bound K _ _ _ ζ root gs F n β hβ s Ω _ _ μ _
    a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr inst κ bound
  choose T W hT hW hHalts hIso using fun ω => (hrun (inst ω) b hb smooth).2
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hnm : n ≤ m := cyclotomicFixedField_finrank_le hm gs
  have hchecks := theorem1_param_checks hm hn1 hnm hH hq_bound
  obtain ⟨hU_compl, hUG⟩ := rlwe_good_event_bounds hm hH hq_bound gs hLaw
  let w : ℝ := Real.sqrt (2 * ((n : ℝ) * m * H) ^ 2)
  let U : Set Ω := {ω | IsUnit (primeReduce F q (a₁ ω))}
  let G : Set Ω := {ω | 2 * w < recoveryDeterminant (scalarPublicLattice
      (scalarRatio (primeReduce F q (a₁ ω)) (primeReduce F q (a₂ ω))))}
  have hsucc : ∀ ω ∈ U ∩ G,
      (1 / 2 : ℝ) ≤ outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
        (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z) := by
    intro ω ⟨hUω, hGω⟩
    have hprom := rlweOriginalScalar_recoveryPromise (inst ω) β hβ (herr ω)
    have hcert := rlweOriginalScalar_certifiable_of_ratio (inst ω) hUω hGω
    have hiso := rlweOriginalScalar_isolated_of_certifiable (inst ω) hprom hcert
    exact (hIso ω hiso).2
  have hprob := certified_twoPhase_probability (U := U) (G := G)
    .of_discrete .of_discrete hU_compl hUG (by norm_num : (0 : ℝ) ≤ 1 / 2) hsucc
  have hnq_le : (n : ℝ) / q ≤ 1 := by linarith [hchecks.2.2.2.2.1.1]
  rw [← ofReal_fifteen_thirtytwo_mul ((n : ℝ) / q) (by positivity) hnq_le] at hprob
  exact ⟨T, W, fun ω => ⟨(hrun (inst ω) b hb smooth).1, hT ω, hW ω, hHalts ω⟩,
    hprob, hchecks.2.2.2.2.2.2⟩

/-- **Theorem 1 (Intrinsic degree smoothness `DegreeSmooth (finrank ℚ F) b` version)**:
same uniform quantum recovery guarantee parameterized by the prime divisors of `n = [F : ℚ]`. -/
theorem rlweScalarRecovery_theorem1_degree :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (m b H q : ℕ) [NeZero m] [hq : Fact q.Prime]
        (hm : 2 ≤ m), 2 ≤ b → (hH : 1 ≤ H) →
        2 ^ 20 * m ^ 4 * H ^ 2 ≤ q →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ),
        let F := cyclotomicFixedField K gs
        let n := Module.finrank ℚ F
        DegreeSmooth n b →
        ∀ (β : Basis (Fin n) ℤ (𝓞 F)),
          (∀ i (σ : F →+* ℂ), ‖σ (β i : F)‖ ≤ m) →
        ∀ (s : PrimeResidue F q)
          (Ω : Type) [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (a₁ a₂ u₁ u₂ e₁ e₂ : Ω → 𝓞 F),
          HasLaw (fun ω => (primeReduce F q (a₁ ω), primeReduce F q (a₂ ω)))
            (MLWE.unif (PrimeResidue F q × PrimeResidue F q)) μ →
          ∀ (h₁ : ∀ ω, primeReduce F q (u₁ ω) = primeReduce F q (a₁ ω) * s + primeReduce F q (e₁ ω))
            (h₂ : ∀ ω, primeReduce F q (u₂ ω) = primeReduce F q (a₂ ω) * s + primeReduce F q (e₂ ω)),
          (∀ ω, InErrorBox β H (e₁ ω) ∧ InErrorBox β H (e₂ ω)) →
          let inst (ω : Ω) : RLWEOriginalScalar :=
            ⟨m, hm, K, ζ, root, gs, q, hq.out.two_le,
              a₁ ω, a₂ ω, u₁ ω, u₂ ω, e₁ ω, e₂ ω, s, h₁ ω, h₂ ω, H, hH⟩
          let κ (ω : Ω) := (wordsOf (inst ω).input).length
          let bound (ω : Ω) :=
            Real.exp (C * periodSmoothSize m b ^ 2) * (1 + (bitSize (inst ω).input : ℝ)) ^ E
          ∃ (T W : Ω → ℕ),
            (∀ ω, QubitsOn P [κ ω] (wordsOf (inst ω).input) (bound ω) ∧
              (T ω : ℝ) ≤ bound ω ∧ W ω ≤ T ω ∧
              HaltsOn P [κ ω] (wordsOf (inst ω).input) (T ω)) ∧
            ENNReal.ofReal ((15 / 32 : ℝ) * (1 - (n : ℝ) / q)) ≤
              ∫⁻ ω, ENNReal.ofReal
                (outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
                  (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z)) ∂μ ∧
            (945 / 2048 : ℝ) < (15 / 32 : ℝ) * (1 - (n : ℝ) / q) := by
  obtain ⟨P, E, C, hC, hrun⟩ := rlweOneFiltration_instance_recovery_degree
  refine ⟨P, E, C, hC, ?_⟩
  intro m b H q _ hq hm hb hH hq_bound K _ _ _ ζ root gs F n smooth β hβ s Ω _ _ μ _
    a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr inst κ bound
  choose T W hT hW hHalts hIso using fun ω => (hrun (inst ω) b hb smooth).2
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hnm : n ≤ m := cyclotomicFixedField_finrank_le hm gs
  have hchecks := theorem1_param_checks hm hn1 hnm hH hq_bound
  obtain ⟨hU_compl, hUG⟩ := rlwe_good_event_bounds hm hH hq_bound gs hLaw
  let w : ℝ := Real.sqrt (2 * ((n : ℝ) * m * H) ^ 2)
  let U : Set Ω := {ω | IsUnit (primeReduce F q (a₁ ω))}
  let G : Set Ω := {ω | 2 * w < recoveryDeterminant (scalarPublicLattice
      (scalarRatio (primeReduce F q (a₁ ω)) (primeReduce F q (a₂ ω))))}
  have hsucc : ∀ ω ∈ U ∩ G,
      (1 / 2 : ℝ) ≤ outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
        (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z) := by
    intro ω ⟨hUω, hGω⟩
    have hprom := rlweOriginalScalar_recoveryPromise (inst ω) β hβ (herr ω)
    have hcert := rlweOriginalScalar_certifiable_of_ratio (inst ω) hUω hGω
    have hiso := rlweOriginalScalar_isolated_of_certifiable (inst ω) hprom hcert
    exact (hIso ω hiso).2
  have hprob := certified_twoPhase_probability (U := U) (G := G)
    .of_discrete .of_discrete hU_compl hUG (by norm_num : (0 : ℝ) ≤ 1 / 2) hsucc
  have hnq_le : (n : ℝ) / q ≤ 1 := by linarith [hchecks.2.2.2.2.1.1]
  rw [← ofReal_fifteen_thirtytwo_mul ((n : ℝ) / q) (by positivity) hnq_le] at hprob
  exact ⟨T, W, fun ω => ⟨(hrun (inst ω) b hb smooth).1, hT ω, hW ω, hHalts ω⟩,
    hprob, hchecks.2.2.2.2.2.2⟩

/-- **Theorem 1 (Quasi-polynomial specialization)**: when `φ(m)` is `c * (log (2m))^A`-smooth,
the worst-case time and qubit bound is `exp (C' * (log (2m))^d) * (1 + bitSize)^E`, with
recovery probability at least `(15 / 32) * (1 - n / q) > 945 / 2048`. -/
theorem rlweScalarRecovery_theorem1_polylog :
    ∃ (P : Prog Empty Empty) (E : ℕ),
      ∀ (A c : ℝ), 0 ≤ A → 1 ≤ c →
      ∃ (C' d : ℝ), 0 < C' ∧ 0 < d ∧
      ∀ (m H q : ℕ) [NeZero m] [hq : Fact q.Prime]
        (hm : 2 ≤ m), TotientSmooth m (c * Real.log (2 * (m : ℝ)) ^ A) → (hH : 1 ≤ H) →
        2 ^ 20 * m ^ 4 * H ^ 2 ≤ q →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ),
        let F := cyclotomicFixedField K gs
        let n := Module.finrank ℚ F
        ∀ (β : Basis (Fin n) ℤ (𝓞 F)),
          (∀ i (σ : F →+* ℂ), ‖σ (β i : F)‖ ≤ m) →
        ∀ (s : PrimeResidue F q)
          (Ω : Type) [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (a₁ a₂ u₁ u₂ e₁ e₂ : Ω → 𝓞 F),
          HasLaw (fun ω => (primeReduce F q (a₁ ω), primeReduce F q (a₂ ω)))
            (MLWE.unif (PrimeResidue F q × PrimeResidue F q)) μ →
          ∀ (h₁ : ∀ ω, primeReduce F q (u₁ ω) = primeReduce F q (a₁ ω) * s + primeReduce F q (e₁ ω))
            (h₂ : ∀ ω, primeReduce F q (u₂ ω) = primeReduce F q (a₂ ω) * s + primeReduce F q (e₂ ω)),
          (∀ ω, InErrorBox β H (e₁ ω) ∧ InErrorBox β H (e₂ ω)) →
          let inst (ω : Ω) : RLWEOriginalScalar :=
            ⟨m, hm, K, ζ, root, gs, q, hq.out.two_le,
              a₁ ω, a₂ ω, u₁ ω, u₂ ω, e₁ ω, e₂ ω, s, h₁ ω, h₂ ω, H, hH⟩
          let κ (ω : Ω) := (wordsOf (inst ω).input).length
          let bound (ω : Ω) :=
            Real.exp (C' * Real.log (2 * (m : ℝ)) ^ d) * (1 + (bitSize (inst ω).input : ℝ)) ^ E
          ∃ (T W : Ω → ℕ),
            (∀ ω, QubitsOn P [κ ω] (wordsOf (inst ω).input) (bound ω) ∧
              (T ω : ℝ) ≤ bound ω ∧ W ω ≤ T ω ∧
              HaltsOn P [κ ω] (wordsOf (inst ω).input) (T ω)) ∧
            ENNReal.ofReal ((15 / 32 : ℝ) * (1 - (n : ℝ) / q)) ≤
              ∫⁻ ω, ENNReal.ofReal
                (outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
                  (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z)) ∂μ ∧
            (945 / 2048 : ℝ) < (15 / 32 : ℝ) * (1 - (n : ℝ) / q) := by
  obtain ⟨P, E, C, hC, hthm⟩ := rlweScalarRecovery_theorem1
  refine ⟨P, E, fun A c hA hc => ?_⟩
  let a := max (2 * A + 1) (4 * A)
  let u := 2 * c
  refine ⟨C * (u ^ 2 + u ^ 4) ^ 2, 2 * a, by dsimp [u]; positivity, by
    have := le_max_left (2 * A + 1) (4 * A)
    dsimp [a]; linarith, ?_⟩
  intro m H q _ hq hm smooth hH hq_bound K _ _ _ ζ root gs F n β hβ s Ω _ _ μ _
    a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr inst κ bound
  let L := Real.log (2 * (m : ℝ))
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by positivity)).2
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ 2 * m by omega)))
  have pos := zero_lt_one.trans_le hL
  have one : 1 ≤ L ^ A := Real.one_le_rpow hL hA
  let b := max 2 ⌊c * L ^ A⌋₊
  have hb_bound : (b : ℝ) ≤ u * L ^ A := by
    simp only [b, Nat.cast_max, Nat.cast_ofNat, max_le_iff]
    have fl := Nat.floor_le (show 0 ≤ c * L ^ A by positivity)
    dsimp [u]; constructor <;> nlinarith
  have sm : TotientSmooth m b := by
    intro p pp dp
    exact Nat.cast_le.mpr
      ((Nat.le_floor (show (p : ℝ) ≤ c * L ^ A from smooth p pp dp)).trans (le_max_right 2 _))
  have part (j : ℕ) : (b : ℝ) ^ j ≤ u ^ j * L ^ (A * j) := by
    simpa [mul_pow, Real.rpow_mul pos.le] using pow_le_pow_left₀ (Nat.cast_nonneg b) hb_bound j
  have term : periodSmoothSize m b ≤ (u ^ 2 + u ^ 4) * L ^ a := by
    unfold periodSmoothSize
    rw [add_mul]
    apply add_le_add
    · calc (b : ℝ) ^ 2 * L
          ≤ (u ^ 2 * L ^ (A * (2 : ℕ))) * L := mul_le_mul_of_nonneg_right (part 2) pos.le
        _ = u ^ 2 * L ^ (2 * A + 1) := by rw [Real.rpow_add_one pos.ne']; push_cast; ring_nf
        _ ≤ u ^ 2 * L ^ a := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hL (le_max_left ..)) (sq_nonneg u)
    · exact (part 4).trans (by gcongr; dsimp [a]; linarith [le_max_right (2 * A + 1) (4 * A)])
  have hS_nonneg : 0 ≤ periodSmoothSize m b := by
    unfold periodSmoothSize
    positivity
  have cost : C * periodSmoothSize m b ^ 2 ≤ C * (u ^ 2 + u ^ 4) ^ 2 * L ^ (2 * a) := by
    rw [mul_comm 2 a, Real.rpow_mul pos.le, Real.rpow_two]
    calc C * periodSmoothSize m b ^ 2
        ≤ C * ((u ^ 2 + u ^ 4) * L ^ a) ^ 2 := by gcongr
      _ = C * (u ^ 2 + u ^ 4) ^ 2 * (L ^ a) ^ 2 := by ring
  obtain ⟨T, W, hworst, hprob, hgt⟩ :=
    hthm m b H q hm (le_max_left ..) sm hH hq_bound K ζ root gs β hβ s Ω μ
      a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr
  have hbound_le : ∀ ω,
      Real.exp (C * periodSmoothSize m b ^ 2) * (1 + (bitSize (inst ω).input : ℝ)) ^ E ≤
        bound ω := fun ω =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr cost) (by positivity)
  refine ⟨T, W, fun ω => ?_, hprob, hgt⟩
  obtain ⟨hqub, hT, hW, hHalt⟩ := hworst ω
  exact ⟨hqub.mono (hbound_le ω), hT.trans (hbound_le ω), hW, hHalt⟩

/-- **Corollary 3 (Certified two-filtration scalar Ring-LWE recovery, ambient `TotientSmooth`)**:
one uniform quantum program achieves worst-case time and qubit bounds on every sample pair,
is **zero-error on every sample pair** (every positive-weight branch outputs either failure `0`
or the exact secret `s`), and recovers the secret with overall probability at least
`8505 / 16384 > 1 / 2`. -/
theorem rlweScalarCertified_corollary3 :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (m b H q : ℕ) [NeZero m] [hq : Fact q.Prime]
        (hm : 2 ≤ m), 2 ≤ b → TotientSmooth m b → (hH : 1 ≤ H) →
        2 ^ 20 * m ^ 4 * H ^ 2 ≤ q →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ),
        let F := cyclotomicFixedField K gs
        let n := Module.finrank ℚ F
        ∀ (β : Basis (Fin n) ℤ (𝓞 F)),
          (∀ i (σ : F →+* ℂ), ‖σ (β i : F)‖ ≤ m) →
        ∀ (s : PrimeResidue F q)
          (Ω : Type) [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (a₁ a₂ u₁ u₂ e₁ e₂ : Ω → 𝓞 F),
          HasLaw (fun ω => (primeReduce F q (a₁ ω), primeReduce F q (a₂ ω)))
            (MLWE.unif (PrimeResidue F q × PrimeResidue F q)) μ →
          ∀ (h₁ : ∀ ω, primeReduce F q (u₁ ω) = primeReduce F q (a₁ ω) * s + primeReduce F q (e₁ ω))
            (h₂ : ∀ ω, primeReduce F q (u₂ ω) = primeReduce F q (a₂ ω) * s + primeReduce F q (e₂ ω)),
          (∀ ω, InErrorBox β H (e₁ ω) ∧ InErrorBox β H (e₂ ω)) →
          let inst (ω : Ω) : RLWEOriginalScalar :=
            ⟨m, hm, K, ζ, root, gs, q, hq.out.two_le,
              a₁ ω, a₂ ω, u₁ ω, u₂ ω, e₁ ω, e₂ ω, s, h₁ ω, h₂ ω, H, hH⟩
          let κ (ω : Ω) := (wordsOf (inst ω).input).length
          let bound (ω : Ω) :=
            Real.exp (C * periodSmoothSize m b ^ 2) * (1 + (bitSize (inst ω).input : ℝ)) ^ E
          ∃ (T W : Ω → ℕ),
            (∀ ω, QubitsOn P [κ ω] (wordsOf (inst ω).input) (bound ω) ∧
              (T ω : ℝ) ≤ bound ω ∧ W ω ≤ T ω ∧
              HaltsOn P [κ ω] (wordsOf (inst ω).input) (T ω)) ∧
            (∀ ω, ∀ r ∈ runs P [κ ω] (T ω) (wordsOf (inst ω).input) (W ω), r.weight ≠ 0 →
              r.out = 0 ∨ ∃ z, (inst ω).Correct z ∧ Says r.out z) ∧
            (8505 / 16384 : ℝ≥0∞) ≤
              ∫⁻ ω, ENNReal.ofReal
                (outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
                  (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z)) ∂μ ∧
            (1 / 2 : ℝ) < 8505 / 16384 := by
  obtain ⟨P, E, C, hC, hrun⟩ := rlweCertifiedTwoTrials_instance_recovery
  refine ⟨P, E, C, hC, ?_⟩
  intro m b H q _ hq hm hb smooth hH hq_bound K _ _ _ ζ root gs F n β hβ s Ω _ _ μ _
    a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr inst κ bound
  have hprom : ∀ ω, (inst ω).toRecoveryOriginalScalar.RecoveryPromise := fun ω =>
    rlweOriginalScalar_recoveryPromise (inst ω) β hβ (herr ω)
  choose T W hT hW hHalts hZero hCert using fun ω => (hrun (inst ω) (hprom ω) b hb smooth).2
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hnm : n ≤ m := cyclotomicFixedField_finrank_le hm gs
  have hchecks := theorem1_param_checks hm hn1 hnm hH hq_bound
  obtain ⟨hU_compl, hUG⟩ := rlwe_good_event_bounds hm hH hq_bound gs hLaw
  let w : ℝ := Real.sqrt (2 * ((n : ℝ) * m * H) ^ 2)
  let U : Set Ω := {ω | IsUnit (primeReduce F q (a₁ ω))}
  let G : Set Ω := {ω | 2 * w < recoveryDeterminant (scalarPublicLattice
      (scalarRatio (primeReduce F q (a₁ ω)) (primeReduce F q (a₂ ω))))}
  have hsucc : ∀ ω ∈ U ∩ G,
      (9 / 16 : ℝ) ≤ outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
        (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z) := by
    intro ω ⟨hUω, hGω⟩
    exact hCert ω (rlweOriginalScalar_certifiable_of_ratio (inst ω) hUω hGω)
  have hprob := certified_twoPhase_probability (U := U) (G := G)
    .of_discrete .of_discrete hU_compl hUG (by norm_num : (0 : ℝ) ≤ 9 / 16) hsucc
  have h63 : (63 / 64 : ℝ≥0∞) ≤ 1 - ENNReal.ofReal ((n : ℝ) / q) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
    have h63' : (63 / 64 : ℝ≥0∞) = ENNReal.ofReal (63 / 64) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [h63']
    exact ENNReal.ofReal_le_ofReal hchecks.2.2.2.2.1.2
  have h15 : (15 / 16 : ℝ≥0∞) = 1 - 1 / 16 := by
    have h15' : (15 / 16 : ℝ≥0∞) = ENNReal.ofReal (15 / 16) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    have h16' : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [h15', h16', ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num
  have h916 : (9 / 16 : ℝ≥0∞) = ENNReal.ofReal (9 / 16) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hfinal : (8505 / 16384 : ℝ≥0∞) ≤
      ∫⁻ ω, ENNReal.ofReal
        (outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
          (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z)) ∂μ := by
    calc (8505 / 16384 : ℝ≥0∞)
        = (63 / 64 : ℝ≥0∞) * (15 / 16) * (9 / 16) := corollary3_prob_bound.1.symm
      _ = ENNReal.ofReal (9 / 16) * (63 / 64 : ℝ≥0∞) * (1 - 1 / 16) := by
          rw [h916, h15]; ring
      _ ≤ ENNReal.ofReal (9 / 16) * (1 - ENNReal.ofReal ((n : ℝ) / q)) * (1 - 1 / 16) := by
          gcongr
      _ ≤ _ := hprob
  exact ⟨T, W, fun ω => ⟨(hrun (inst ω) (hprom ω) b hb smooth).1, hT ω, hW ω, hHalts ω⟩,
    hZero, hfinal, corollary3_prob_bound.2⟩

/-- **Corollary 3 (Intrinsic degree smoothness `DegreeSmooth (finrank ℚ F) b` version)**:
certified zero-error two-filtration recovery with probability at least `8505 / 16384 > 1 / 2`. -/
theorem rlweScalarCertified_corollary3_degree :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (m b H q : ℕ) [NeZero m] [hq : Fact q.Prime]
        (hm : 2 ≤ m), 2 ≤ b → (hH : 1 ≤ H) →
        2 ^ 20 * m ^ 4 * H ^ 2 ≤ q →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ),
        let F := cyclotomicFixedField K gs
        let n := Module.finrank ℚ F
        DegreeSmooth n b →
        ∀ (β : Basis (Fin n) ℤ (𝓞 F)),
          (∀ i (σ : F →+* ℂ), ‖σ (β i : F)‖ ≤ m) →
        ∀ (s : PrimeResidue F q)
          (Ω : Type) [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (a₁ a₂ u₁ u₂ e₁ e₂ : Ω → 𝓞 F),
          HasLaw (fun ω => (primeReduce F q (a₁ ω), primeReduce F q (a₂ ω)))
            (MLWE.unif (PrimeResidue F q × PrimeResidue F q)) μ →
          ∀ (h₁ : ∀ ω, primeReduce F q (u₁ ω) = primeReduce F q (a₁ ω) * s + primeReduce F q (e₁ ω))
            (h₂ : ∀ ω, primeReduce F q (u₂ ω) = primeReduce F q (a₂ ω) * s + primeReduce F q (e₂ ω)),
          (∀ ω, InErrorBox β H (e₁ ω) ∧ InErrorBox β H (e₂ ω)) →
          let inst (ω : Ω) : RLWEOriginalScalar :=
            ⟨m, hm, K, ζ, root, gs, q, hq.out.two_le,
              a₁ ω, a₂ ω, u₁ ω, u₂ ω, e₁ ω, e₂ ω, s, h₁ ω, h₂ ω, H, hH⟩
          let κ (ω : Ω) := (wordsOf (inst ω).input).length
          let bound (ω : Ω) :=
            Real.exp (C * periodSmoothSize m b ^ 2) * (1 + (bitSize (inst ω).input : ℝ)) ^ E
          ∃ (T W : Ω → ℕ),
            (∀ ω, QubitsOn P [κ ω] (wordsOf (inst ω).input) (bound ω) ∧
              (T ω : ℝ) ≤ bound ω ∧ W ω ≤ T ω ∧
              HaltsOn P [κ ω] (wordsOf (inst ω).input) (T ω)) ∧
            (∀ ω, ∀ r ∈ runs P [κ ω] (T ω) (wordsOf (inst ω).input) (W ω), r.weight ≠ 0 →
              r.out = 0 ∨ ∃ z, (inst ω).Correct z ∧ Says r.out z) ∧
            (8505 / 16384 : ℝ≥0∞) ≤
              ∫⁻ ω, ENNReal.ofReal
                (outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
                  (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z)) ∂μ ∧
            (1 / 2 : ℝ) < 8505 / 16384 := by
  obtain ⟨P, E, C, hC, hrun⟩ := rlweCertifiedTwoTrials_instance_recovery_degree
  refine ⟨P, E, C, hC, ?_⟩
  intro m b H q _ hq hm hb hH hq_bound K _ _ _ ζ root gs F n smooth β hβ s Ω _ _ μ _
    a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr inst κ bound
  have hprom : ∀ ω, (inst ω).toRecoveryOriginalScalar.RecoveryPromise := fun ω =>
    rlweOriginalScalar_recoveryPromise (inst ω) β hβ (herr ω)
  choose T W hT hW hHalts hZero hCert using fun ω => (hrun (inst ω) (hprom ω) b hb smooth).2
  have hn1 : 1 ≤ n := Module.finrank_pos
  have hnm : n ≤ m := cyclotomicFixedField_finrank_le hm gs
  have hchecks := theorem1_param_checks hm hn1 hnm hH hq_bound
  obtain ⟨hU_compl, hUG⟩ := rlwe_good_event_bounds hm hH hq_bound gs hLaw
  let w : ℝ := Real.sqrt (2 * ((n : ℝ) * m * H) ^ 2)
  let U : Set Ω := {ω | IsUnit (primeReduce F q (a₁ ω))}
  let G : Set Ω := {ω | 2 * w < recoveryDeterminant (scalarPublicLattice
      (scalarRatio (primeReduce F q (a₁ ω)) (primeReduce F q (a₂ ω))))}
  have hsucc : ∀ ω ∈ U ∩ G,
      (9 / 16 : ℝ) ≤ outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
        (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z) := by
    intro ω ⟨hUω, hGω⟩
    exact hCert ω (rlweOriginalScalar_certifiable_of_ratio (inst ω) hUω hGω)
  have hprob := certified_twoPhase_probability (U := U) (G := G)
    .of_discrete .of_discrete hU_compl hUG (by norm_num : (0 : ℝ) ≤ 9 / 16) hsucc
  have h63 : (63 / 64 : ℝ≥0∞) ≤ 1 - ENNReal.ofReal ((n : ℝ) / q) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
    have h63' : (63 / 64 : ℝ≥0∞) = ENNReal.ofReal (63 / 64) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [h63']
    exact ENNReal.ofReal_le_ofReal hchecks.2.2.2.2.1.2
  have h15 : (15 / 16 : ℝ≥0∞) = 1 - 1 / 16 := by
    have h15' : (15 / 16 : ℝ≥0∞) = ENNReal.ofReal (15 / 16) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    have h16' : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [h15', h16', ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num
  have h916 : (9 / 16 : ℝ≥0∞) = ENNReal.ofReal (9 / 16) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hfinal : (8505 / 16384 : ℝ≥0∞) ≤
      ∫⁻ ω, ENNReal.ofReal
        (outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
          (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z)) ∂μ := by
    calc (8505 / 16384 : ℝ≥0∞)
        = (63 / 64 : ℝ≥0∞) * (15 / 16) * (9 / 16) := corollary3_prob_bound.1.symm
      _ = ENNReal.ofReal (9 / 16) * (63 / 64 : ℝ≥0∞) * (1 - 1 / 16) := by
          rw [h916, h15]; ring
      _ ≤ ENNReal.ofReal (9 / 16) * (1 - ENNReal.ofReal ((n : ℝ) / q)) * (1 - 1 / 16) := by
          gcongr
      _ ≤ _ := hprob
  exact ⟨T, W, fun ω => ⟨(hrun (inst ω) (hprom ω) b hb smooth).1, hT ω, hW ω, hHalts ω⟩,
    hZero, hfinal, corollary3_prob_bound.2⟩

end PrimeFiltration
