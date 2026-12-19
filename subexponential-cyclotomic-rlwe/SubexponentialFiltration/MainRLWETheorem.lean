import SubexponentialFiltration.ErrorEnergy
import SubexponentialFiltration.SharpSeparation
import SubexponentialFiltration.SubexpRLWECompile
import SubexponentialFiltration.PaperTheorems

namespace SubexponentialFiltration

open QL QL.P01 NumberField Module Matrix Ideal MeasureTheory ProbabilityTheory Crypto
  PrimeFiltration OneField
open scoped ENNReal

/-! ## Helper Lemmas -/

/-- Any `SubexpRLWEOriginalScalar` whose errors lie in the coordinate box `InErrorBox β I.H`
for a specified integral basis `β` satisfies `I.toRecoveryOriginalScalar.RecoveryPromise`. -/
theorem subexpRLWEOriginalScalar_recoveryPromise (I : SubexpRLWEOriginalScalar)
    (β : Basis (Fin (Module.finrank ℚ I.F)) ℤ (𝓞 I.F))
    (hβ : IsSpecifiedBasis I.root I.F β)
    (herr : InErrorBox β I.H I.e₁ ∧ InErrorBox β I.H I.e₂) :
    I.toRecoveryOriginalScalar.RecoveryPromise := by
  let R := I.toRecoveryOriginalScalar
  let U : ℝ := (subexpErrorEnergyCap I.m (Module.finrank ℚ I.F) I.H : ℝ)
  let w : ℝ := Real.sqrt (2 * U)
  have hdeg : 1 ≤ Module.finrank ℚ I.F := Module.finrank_pos
  have hU : 0 < U := Nat.cast_pos.mpr (subexpErrorEnergyCap_pos I.large hdeg I.hH)
  have hw_arg_pos : (0 : ℝ) < 2 * U := by positivity
  have hw : 0 < w := Real.sqrt_pos.2 hw_arg_pos
  have hwSq : (R.wh : ℝ) = w ^ 2 := by
    rw [Real.sq_sqrt hw_arg_pos.le]
    change (((2 * subexpErrorEnergyCap I.m (Module.finrank ℚ I.F) I.H : ℕ) : ℚ) : ℝ) = _
    push_cast
    rfl
  refine ⟨w, hw, hwSq, fun (t : 𝓞 I.F) ht => ?_⟩
  change primeReduce I.F I.q I.a₁ * primeReduce I.F I.q t = 1 at ht
  have he₁ : meanSquareTrace I.F (I.e₁ : I.F) ≤ U :=
    lemma1_errorEnergy I.large I.root I.F hβ herr.1
  have he₂ : meanSquareTrace I.F (I.e₂ : I.F) ≤ U :=
    lemma1_errorEnergy I.large I.root I.F hβ herr.2
  have hratio : R.plantedRatio t w ≤ 2 * w :=
    (scalarLine_plantedRatio_le_of_meanSquare hU hw R.hh hwSq
      (Real.sq_sqrt hw_arg_pos.le).ge he₁ he₂).2.2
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

/-- If `a₁` is a unit modulo `q` and the public lattice at `scalarRatio (a₁ mod q) (a₂ mod q)`
has minimum normalized determinant strictly exceeding `2 * sqrt (2 * U)`, then
`I.toRecoveryOriginalScalar` is `Certifiable`. -/
theorem subexpRLWEOriginalScalar_certifiable_of_ratio (I : SubexpRLWEOriginalScalar)
    (hunit : IsUnit (primeReduce I.F I.q I.a₁))
    (hdet : 2 * Real.sqrt (2 * (subexpErrorEnergyCap I.m (Module.finrank ℚ I.F) I.H : ℝ)) <
      recoveryDeterminant (scalarPublicLattice
        (scalarRatio (primeReduce I.F I.q I.a₁) (primeReduce I.F I.q I.a₂)))) :
    I.toRecoveryOriginalScalar.Certifiable := by
  let U : ℝ := (subexpErrorEnergyCap I.m (Module.finrank ℚ I.F) I.H : ℝ)
  let w : ℝ := Real.sqrt (2 * U)
  have hdeg : 1 ≤ Module.finrank ℚ I.F := Module.finrank_pos
  have hU : 0 < U := Nat.cast_pos.mpr (subexpErrorEnergyCap_pos I.large hdeg I.hH)
  have hw_arg_pos : (0 : ℝ) < 2 * U := by positivity
  have hw : 0 < w := Real.sqrt_pos.2 hw_arg_pos
  have hwSq : (I.toRecoveryOriginalScalar.wh : ℝ) = w ^ 2 := by
    rw [Real.sq_sqrt hw_arg_pos.le]
    change (((2 * subexpErrorEnergyCap I.m (Module.finrank ℚ I.F) I.H : ℕ) : ℚ) : ℝ) = _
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

/-- A `RecoveryPromise` combined with `Certifiable` yields `I.Isolated`. -/
theorem subexpRLWEOriginalScalar_isolated_of_certifiable (I : SubexpRLWEOriginalScalar)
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

private theorem ofReal_subexp_prob (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ENNReal.ofReal ((1 - x) * (15 / 16) * (2 / 3)) =
      ENNReal.ofReal (2 / 3) * (1 - ENNReal.ofReal x) * (1 - 1 / 16) := by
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

/-! ## Main Theorem 1 (`thm:main`, `attack.tex`) -/

/-- **Theorem 1 (`thm:main`, `attack.tex`)**: Two-sample scalar Ring-LWE recovery over any
cyclotomic subfield `F = ℚ(ζ_M)^G` under the sharp three-branch modulus condition
`SubexpModulusCond M d H q` (eq. (1)) and specified integral basis `IsSpecifiedBasis`.
A single uniform quantum program runs in worst-case time
`exp (C * sqrt (n * log (2 * n))) * (1 + B) ^ E` and simultaneous space
`exp (C * log (2 * n) ^ 2) * (1 + B) ^ E` (where `n = φ(M)` and `B` is the input bit-size),
and recovers the secret with overall probability at least `(1 - d / q) * (15 / 16) * (2 / 3)`. -/
theorem subexpRLWE_theorem1 :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (M H q : ℕ) [NeZero M] [hq : Fact q.Prime]
        (hM : 3 ≤ M) (hH : 1 ≤ H),
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ M) (gs : List (ZMod M)ˣ),
        let F := cyclotomicFixedField K gs
        let d := Module.finrank ℚ F
        SubexpModulusCond M d H q →
        ∀ (β : Basis (Fin d) ℤ (𝓞 F)),
          IsSpecifiedBasis root F β →
        ∀ (s : PrimeResidue F q)
          (Ω : Type) [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (a₁ a₂ u₁ u₂ e₁ e₂ : Ω → 𝓞 F),
          HasLaw (fun ω => (primeReduce F q (a₁ ω), primeReduce F q (a₂ ω)))
            (MLWE.unif (PrimeResidue F q × PrimeResidue F q)) μ →
          ∀ (h₁ : ∀ ω, primeReduce F q (u₁ ω) = primeReduce F q (a₁ ω) * s + primeReduce F q (e₁ ω))
            (h₂ : ∀ ω, primeReduce F q (u₂ ω) = primeReduce F q (a₂ ω) * s + primeReduce F q (e₂ ω)),
          (∀ ω, InErrorBox β H (e₁ ω) ∧ InErrorBox β H (e₂ ω)) →
          let inst (ω : Ω) : SubexpRLWEOriginalScalar :=
            ⟨M, hM, K, ζ, root, gs, q, hq.out.two_le,
              a₁ ω, a₂ ω, u₁ ω, u₂ ω, e₁ ω, e₂ ω, s, h₁ ω, h₂ ω, H, hH⟩
          let κ (ω : Ω) := (wordsOf (inst ω).input).length
          let n : ℝ := M.totient
          let B (ω : Ω) : ℝ := bitSize (inst ω).input
          let timeBound (ω : Ω) :=
            Real.exp (C * Real.sqrt (n * Real.log (2 * n))) * (1 + B ω) ^ E
          let qubitBound (ω : Ω) :=
            Real.exp (C * Real.log (2 * n) ^ 2) * (1 + B ω) ^ E
          ∃ (T W : Ω → ℕ),
            (∀ ω, QubitsOn P [κ ω] (wordsOf (inst ω).input) (qubitBound ω) ∧
              (T ω : ℝ) ≤ timeBound ω ∧ W ω ≤ T ω ∧
              HaltsOn P [κ ω] (wordsOf (inst ω).input) (T ω)) ∧
            ENNReal.ofReal ((1 - (d : ℝ) / q) * (15 / 16) * (2 / 3)) ≤
              ∫⁻ ω, ENNReal.ofReal
                (outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
                  (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z)) ∂μ := by
  obtain ⟨P, E, C, hC, hrun⟩ := subexpRLWE_instance_recovery
  refine ⟨P, E, C, hC, ?_⟩
  intro M H q _ hq hM hH K _ _ _ ζ root gs F d hq_cond β hβ s Ω _ _ μ _
    a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr inst κ n B timeBound qubitBound
  choose T W hT hW hHalts hIso using fun ω => (hrun (inst ω)).2
  have hd1 : 1 ≤ d := Module.finrank_pos
  have hdm : d ≤ M.totient := by
    have hdvd : d ∣ Module.finrank ℚ K :=
      ⟨Module.finrank F K, (Module.finrank_mul_finrank ℚ F K).symm⟩
    rw [IsCyclotomicExtension.Rat.finrank M K] at hdvd
    exact Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) hdvd
  have hchecks := subexp_param_checks hM hd1 hdm hH hq_cond
  obtain ⟨hU_compl, hUG⟩ := subexp_good_event_bounds hM hH gs hq_cond hLaw
  let w : ℝ := Real.sqrt (2 * (subexpErrorEnergyCap M d H : ℝ))
  let U : Set Ω := {ω | IsUnit (primeReduce F q (a₁ ω))}
  let G : Set Ω := {ω | 2 * w < recoveryDeterminant (scalarPublicLattice
      (scalarRatio (primeReduce F q (a₁ ω)) (primeReduce F q (a₂ ω))))}
  have hsucc : ∀ ω ∈ U ∩ G,
      (2 / 3 : ℝ) ≤ outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
        (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z) := by
    intro ω ⟨hUω, hGω⟩
    have hprom := subexpRLWEOriginalScalar_recoveryPromise (inst ω) β hβ (herr ω)
    have hcert := subexpRLWEOriginalScalar_certifiable_of_ratio (inst ω) hUω hGω
    have hiso := subexpRLWEOriginalScalar_isolated_of_certifiable (inst ω) hprom hcert
    exact (hIso ω hiso).2
  have hprob := certified_twoPhase_probability (U := U) (G := G)
    .of_discrete .of_discrete hU_compl hUG (by norm_num : (0 : ℝ) ≤ 2 / 3) hsucc
  have hdq_le : (d : ℝ) / q ≤ 1 := hchecks.2.2.2.le
  rw [← ofReal_subexp_prob ((d : ℝ) / q) (by positivity) hdq_le] at hprob
  exact ⟨T, W, fun ω => ⟨(hrun (inst ω)).1, hT ω, hW ω, hHalts ω⟩, hprob⟩

/-! ## Explicit Branch Corollaries (Cases 1–3 of eq. (1)) -/

/-- **Theorem 1, Case 1 (Power-of-two full cyclotomic field)**:
`F = K = ℚ(ζ_M)` with `M = 2^k ≥ 4`, power integral basis `1, ζ, ..., ζ^{n-1}`,
and modulus `q ≥ max {8 γ_n^2 n H^2, 4 n^2}`. -/
theorem subexpRLWE_theorem1_pow2 :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (M H q : ℕ) [NeZero M] [hq : Fact q.Prime]
        (hM : 3 ≤ M) (_hpow2 : isPow2Nat M = true) (hH : 1 ≤ H),
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ M) (gs : List (ZMod M)ˣ),
        let F := cyclotomicFixedField K gs
        let d := Module.finrank ℚ F
        d = M.totient →
        max (8 * (gammaD M.totient) ^ 2 * (M.totient * H ^ 2)) (4 * M.totient ^ 2) ≤ q →
        ∀ (β : Basis (Fin d) ℤ (𝓞 F)),
          IsPowerIntegralBasis root F β →
        ∀ (s : PrimeResidue F q)
          (Ω : Type) [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (a₁ a₂ u₁ u₂ e₁ e₂ : Ω → 𝓞 F),
          HasLaw (fun ω => (primeReduce F q (a₁ ω), primeReduce F q (a₂ ω)))
            (MLWE.unif (PrimeResidue F q × PrimeResidue F q)) μ →
          ∀ (h₁ : ∀ ω, primeReduce F q (u₁ ω) = primeReduce F q (a₁ ω) * s + primeReduce F q (e₁ ω))
            (h₂ : ∀ ω, primeReduce F q (u₂ ω) = primeReduce F q (a₂ ω) * s + primeReduce F q (e₂ ω)),
          (∀ ω, InErrorBox β H (e₁ ω) ∧ InErrorBox β H (e₂ ω)) →
          let inst (ω : Ω) : SubexpRLWEOriginalScalar :=
            ⟨M, hM, K, ζ, root, gs, q, hq.out.two_le,
              a₁ ω, a₂ ω, u₁ ω, u₂ ω, e₁ ω, e₂ ω, s, h₁ ω, h₂ ω, H, hH⟩
          let κ (ω : Ω) := (wordsOf (inst ω).input).length
          let n : ℝ := M.totient
          let B (ω : Ω) : ℝ := bitSize (inst ω).input
          let timeBound (ω : Ω) :=
            Real.exp (C * Real.sqrt (n * Real.log (2 * n))) * (1 + B ω) ^ E
          let qubitBound (ω : Ω) :=
            Real.exp (C * Real.log (2 * n) ^ 2) * (1 + B ω) ^ E
          ∃ (T W : Ω → ℕ),
            (∀ ω, QubitsOn P [κ ω] (wordsOf (inst ω).input) (qubitBound ω) ∧
              (T ω : ℝ) ≤ timeBound ω ∧ W ω ≤ T ω ∧
              HaltsOn P [κ ω] (wordsOf (inst ω).input) (T ω)) ∧
            ENNReal.ofReal ((1 - (d : ℝ) / q) * (15 / 16) * (2 / 3)) ≤
              ∫⁻ ω, ENNReal.ofReal
                (outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
                  (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z)) ∂μ := by
  obtain ⟨P, E, C, hC, hmain⟩ := subexpRLWE_theorem1
  refine ⟨P, E, C, hC, ?_⟩
  intro M H q _ hq hM hpow2 hH K _ _ _ ζ root gs F d hfull hq_le β hβ s Ω _ _ μ _
    a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr
  have hcond : SubexpModulusCond M d H q := by
    unfold SubexpModulusCond subexpErrorEnergyCap subexpDiscrCap
    simp only [hfull, hpow2, and_self, ↓reduceIte]
    exact hq_le
  have hspec : IsSpecifiedBasis root F β := by
    unfold IsSpecifiedBasis
    rw [ite_eq_left hfull]
    exact hβ
  exact hmain M H q hM hH K ζ root gs hcond β hspec s Ω μ a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr

/-- **Theorem 1, Case 2 (General full cyclotomic field)**:
`F = K = ℚ(ζ_M)` for any conductor `M ≥ 3`, power integral basis `1, ζ, ..., ζ^{n-1}`,
and modulus `q ≥ max {8 γ_n^2 M H^2, 4 M^2}`. -/
theorem subexpRLWE_theorem1_full :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (M H q : ℕ) [NeZero M] [hq : Fact q.Prime]
        (hM : 3 ≤ M) (hH : 1 ≤ H),
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ M) (gs : List (ZMod M)ˣ),
        let F := cyclotomicFixedField K gs
        let d := Module.finrank ℚ F
        d = M.totient →
        max (8 * (gammaD M.totient) ^ 2 * (M * H ^ 2)) (4 * M ^ 2) ≤ q →
        ∀ (β : Basis (Fin d) ℤ (𝓞 F)),
          IsPowerIntegralBasis root F β →
        ∀ (s : PrimeResidue F q)
          (Ω : Type) [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (a₁ a₂ u₁ u₂ e₁ e₂ : Ω → 𝓞 F),
          HasLaw (fun ω => (primeReduce F q (a₁ ω), primeReduce F q (a₂ ω)))
            (MLWE.unif (PrimeResidue F q × PrimeResidue F q)) μ →
          ∀ (h₁ : ∀ ω, primeReduce F q (u₁ ω) = primeReduce F q (a₁ ω) * s + primeReduce F q (e₁ ω))
            (h₂ : ∀ ω, primeReduce F q (u₂ ω) = primeReduce F q (a₂ ω) * s + primeReduce F q (e₂ ω)),
          (∀ ω, InErrorBox β H (e₁ ω) ∧ InErrorBox β H (e₂ ω)) →
          let inst (ω : Ω) : SubexpRLWEOriginalScalar :=
            ⟨M, hM, K, ζ, root, gs, q, hq.out.two_le,
              a₁ ω, a₂ ω, u₁ ω, u₂ ω, e₁ ω, e₂ ω, s, h₁ ω, h₂ ω, H, hH⟩
          let κ (ω : Ω) := (wordsOf (inst ω).input).length
          let n : ℝ := M.totient
          let B (ω : Ω) : ℝ := bitSize (inst ω).input
          let timeBound (ω : Ω) :=
            Real.exp (C * Real.sqrt (n * Real.log (2 * n))) * (1 + B ω) ^ E
          let qubitBound (ω : Ω) :=
            Real.exp (C * Real.log (2 * n) ^ 2) * (1 + B ω) ^ E
          ∃ (T W : Ω → ℕ),
            (∀ ω, QubitsOn P [κ ω] (wordsOf (inst ω).input) (qubitBound ω) ∧
              (T ω : ℝ) ≤ timeBound ω ∧ W ω ≤ T ω ∧
              HaltsOn P [κ ω] (wordsOf (inst ω).input) (T ω)) ∧
            ENNReal.ofReal ((1 - (d : ℝ) / q) * (15 / 16) * (2 / 3)) ≤
              ∫⁻ ω, ENNReal.ofReal
                (outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
                  (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z)) ∂μ := by
  obtain ⟨P, E, C, hC, hmain⟩ := subexpRLWE_theorem1
  refine ⟨P, E, C, hC, ?_⟩
  intro M H q _ hq hM hH K _ _ _ ζ root gs F d hfull hq_le β hβ s Ω _ _ μ _
    a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr
  have hcond : SubexpModulusCond M d H q := by
    unfold SubexpModulusCond subexpErrorEnergyCap subexpDiscrCap
    rw [hfull]
    have hφM : M.totient ≤ M := Nat.totient_le M
    by_cases hpow2 : isPow2Nat M = true
    · simp only [hpow2, and_self, ↓reduceIte]
      refine le_trans ?_ hq_le
      refine max_le_max ?_ ?_
      · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hφM)
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hφM 2)
    · simp only [hpow2, ↓reduceIte]
      exact hq_le
  have hspec : IsSpecifiedBasis root F β := by
    unfold IsSpecifiedBasis
    rw [ite_eq_left hfull]
    exact hβ
  exact hmain M H q hM hH K ζ root gs hcond β hspec s Ω μ a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr

/-- **Theorem 1, Case 3 (Proper cyclotomic subfield)**:
`F ⊊ K = ℚ(ζ_M)` (`d < φ(M)`), trace-Hermite integral basis `IsTraceHermiteBasis`,
and modulus `q ≥ max {8 γ_d^2 M n d H^2, 4 M^2}`. -/
theorem subexpRLWE_theorem1_subfield :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (M H q : ℕ) [NeZero M] [hq : Fact q.Prime]
        (hM : 3 ≤ M) (hH : 1 ≤ H),
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ M) (gs : List (ZMod M)ˣ),
        let F := cyclotomicFixedField K gs
        let d := Module.finrank ℚ F
        d < M.totient →
        max (8 * (gammaD d) ^ 2 * (M * M.totient * d * H ^ 2)) (4 * M ^ 2) ≤ q →
        ∀ (β : Basis (Fin d) ℤ (𝓞 F)),
          IsTraceHermiteBasis root F β →
        ∀ (s : PrimeResidue F q)
          (Ω : Type) [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
          (μ : Measure Ω) [IsProbabilityMeasure μ]
          (a₁ a₂ u₁ u₂ e₁ e₂ : Ω → 𝓞 F),
          HasLaw (fun ω => (primeReduce F q (a₁ ω), primeReduce F q (a₂ ω)))
            (MLWE.unif (PrimeResidue F q × PrimeResidue F q)) μ →
          ∀ (h₁ : ∀ ω, primeReduce F q (u₁ ω) = primeReduce F q (a₁ ω) * s + primeReduce F q (e₁ ω))
            (h₂ : ∀ ω, primeReduce F q (u₂ ω) = primeReduce F q (a₂ ω) * s + primeReduce F q (e₂ ω)),
          (∀ ω, InErrorBox β H (e₁ ω) ∧ InErrorBox β H (e₂ ω)) →
          let inst (ω : Ω) : SubexpRLWEOriginalScalar :=
            ⟨M, hM, K, ζ, root, gs, q, hq.out.two_le,
              a₁ ω, a₂ ω, u₁ ω, u₂ ω, e₁ ω, e₂ ω, s, h₁ ω, h₂ ω, H, hH⟩
          let κ (ω : Ω) := (wordsOf (inst ω).input).length
          let n : ℝ := M.totient
          let B (ω : Ω) : ℝ := bitSize (inst ω).input
          let timeBound (ω : Ω) :=
            Real.exp (C * Real.sqrt (n * Real.log (2 * n))) * (1 + B ω) ^ E
          let qubitBound (ω : Ω) :=
            Real.exp (C * Real.log (2 * n) ^ 2) * (1 + B ω) ^ E
          ∃ (T W : Ω → ℕ),
            (∀ ω, QubitsOn P [κ ω] (wordsOf (inst ω).input) (qubitBound ω) ∧
              (T ω : ℝ) ≤ timeBound ω ∧ W ω ≤ T ω ∧
              HaltsOn P [κ ω] (wordsOf (inst ω).input) (T ω)) ∧
            ENNReal.ofReal ((1 - (d : ℝ) / q) * (15 / 16) * (2 / 3)) ≤
              ∫⁻ ω, ENNReal.ofReal
                (outputWeight P [κ ω] (T ω) (wordsOf (inst ω).input)
                  (fun out : BitVec (W ω) => ∃ z, (inst ω).Correct z ∧ Says out z)) ∂μ := by
  obtain ⟨P, E, C, hC, hmain⟩ := subexpRLWE_theorem1
  refine ⟨P, E, C, hC, ?_⟩
  intro M H q _ hq hM hH K _ _ _ ζ root gs F d hsub hq_le β hβ s Ω _ _ μ _
    a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr
  have hne : d ≠ M.totient := ne_of_lt hsub
  have hcond : SubexpModulusCond M d H q := by
    unfold SubexpModulusCond subexpErrorEnergyCap subexpDiscrCap
    simp only [hne, false_and, ↓reduceIte]
    exact hq_le
  have hspec : IsSpecifiedBasis root F β := by
    unfold IsSpecifiedBasis
    rw [ite_eq_right hne]
    exact hβ
  exact hmain M H q hM hH K ζ root gs hcond β hspec s Ω μ a₁ a₂ u₁ u₂ e₁ e₂ hLaw h₁ h₂ herr

end SubexponentialFiltration
