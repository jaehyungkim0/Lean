import SubexponentialFiltration.SubexpParams
import PrimeFiltration.MainRLWETheorem

namespace SubexponentialFiltration

open PrimeFiltration QL QL.Euclid QL.P01 NumberField Module MeasureTheory ProbabilityTheory Crypto OneField
open scoped ENNReal

/-! ## Section 1: Sharp separation in a random graph lattice (Lemma 12) -/

/-- **Lemma 12 (`lem:separation`)**: Sharp separation in a random rank-2 scalar public graph
lattice over a cyclotomic subfield `F = cyclotomicFixedField K gs`. Given a root-discriminant
bound `scalarRootDiscr F ≤ D`, a prime modulus `q` with `4 * D ^ 2 ≤ q` and `d + 1 ≤ q`, and
a separation factor `γ > 1`, the probability over uniform `A ∈ R/qR` that the unit-covolume
minimum normalized determinant is at most `√q / γ` is at most
`(9 / 4) * (2 * exp 1 + 1) * γ ^ (-d)`. -/
theorem lemma12_separation
    {M : ℕ} [NeZero M] (hM : 3 ≤ M)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    (gs : List (ZMod M)ˣ)
    {D : ℝ} (hD : scalarRootDiscr (cyclotomicFixedField K gs) ≤ D)
    {q : ℕ} [hq : Fact q.Prime]
    (hq_D : 4 * D ^ 2 ≤ (q : ℝ))
    (hq_d : Module.finrank ℚ (cyclotomicFixedField K gs) + 1 ≤ q)
    {γ : ℝ} (hγ : 1 < γ) :
    let F := cyclotomicFixedField K gs
    let d := Module.finrank ℚ F
    (MLWE.unif (PrimeResidue F q)).real
      {A | recoveryDeterminant (scalarPublicLattice A) ≤ Real.sqrt q / γ} ≤
      (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * γ ^ (-(d : ℤ)) := by
  have _ := hM
  dsimp only
  let F := cyclotomicFixedField K gs
  let d := Module.finrank ℚ F
  let publicWeight : Fin 2 → ℚ := ![1, 1]
  let pos : ∀ j : Fin 2, 0 < publicWeight j := fun j => by fin_cases j <;> norm_num [publicWeight]
  let Λ (A : PrimeResidue F q) :=
    recoveryGraphLattice (fun (_ : Fin 1) (_ : Fin 1) => A)
      (finSumFinEquiv (m := 1) (n := 1)).symm (recoveryWeightMetric publicWeight pos)
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 hq.out.pos
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq_pos
  have hD_pos : 0 < D := scalarRootDiscr_pos.trans_le hD
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ
  set T : ℝ := Real.sqrt D
  set η : ℝ := Real.log γ
  have hη : 0 < η := Real.log_pos hγ
  have hT_discr : Real.sqrt (scalarRootDiscr F) ≤ T := Real.sqrt_le_sqrt hD
  have hq_T : 2 * T ^ 2 ≤ Real.sqrt q := by
    rw [Real.sq_sqrt hD_pos.le]
    refine Real.le_sqrt (by positivity) hq_pos.le |>.2 ?_
    nlinarith
  -- Step 1: Expected Gaussian mass bound via `scalarPublicMass_sum_le`
  obtain ⟨conj, hconj⟩ := recoverySubfield_conj (K := K) (generators := gs)
  have hexpect :
      ∫ A, gaussianMass (Real.sqrt q)
            (imageZ (scalarProdEmb F 2).toAddMonoidHom (Λ A).carrierModule : Set (ScalarProdSpace F 2))
            ∂MLWE.unif (PrimeResidue F q) ≤
        (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) :=
    (scalarPublicLattice_expectedMass_le (F := F) (q := q) hs).trans
      (scalarPublicMass_sum_le conj hconj hq_d hT_discr hq_T)
  -- Step 2: Event inclusion via Poisson summation on the minimizing `𝓞 F`-submodule
  have hmetric_eq : recoveryWeightMetric (F := F) publicWeight pos = scalarUnitMetric 2 := by
    ext v i j
    fin_cases i <;> fin_cases j <;> simp [recoveryWeightMetric, scalarUnitMetric, publicWeight]
  have hthresh : Real.sqrt q / γ = Real.exp (-η) * Real.sqrt q := by
    rw [Real.exp_neg, Real.exp_log hγ_pos, div_eq_inv_mul]
  have hsub :
      {A : PrimeResidue F q | recoveryDeterminant (scalarPublicLattice A) ≤ Real.sqrt q / γ} ⊆
        {A : PrimeResidue F q | Real.exp (η * d) ≤
          gaussianMass (Real.sqrt q)
            (imageZ (scalarProdEmb F 2).toAddMonoidHom (Λ A).carrierModule : Set (ScalarProdSpace F 2))} := by
    intro A hA
    change recoveryDeterminant (Λ A) ≤ Real.sqrt q / γ at hA
    rw [hthresh] at hA
    have : (Λ A).Full := recoveryGraphLattice_full _ _ _ hq.out.ne_zero
    have hrank_pos : 0 < (Λ A).rank := by rw [(Λ A).rk_fin]; norm_num
    let W := (Λ A).degree.term 1
    have hW_fg : W.val.FG := (Λ A).fg_of_le W.property.le
    have hlen_pos : 0 < (Λ A).degree.len := by
      by_contra! h
      have eq := (Λ A).degree.len_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      have ranks := congrArg (Λ A).degree.rk eq
      rw [(Λ A).degree.rk_bot, (Λ A).degree_rk_top] at ranks
      omega
    have hs_pos : 0 < moduleRank W.val := by
      have h := (Λ A).degree.rk_strictMono ((Λ A).degree.term_lt_term (i := 0) Nat.zero_lt_one hlen_pos)
      rw [Degree.term_zero, (Λ A).degree.rk_bot] at h
      exact h
    let Y_L := imageZ (scalarProdEmb F 2).toAddMonoidHom W.val
    let Λ_L := imageZ (scalarProdEmb F 2).toAddMonoidHom (Λ A).carrierModule
    have hY_lat : IsDiscreteLattice Y_L := scalarProdEmb_isDiscrete hW_fg
    have hΛ_lat : IsDiscreteLattice Λ_L := scalarProdEmb_isDiscrete (Λ A).finitelyGenerated
    have hY_rk : latticeRank Y_L = moduleRank W.val * d := scalarProdEmb_rank hW_fg
    have hY_covol : covolume Y_L = recoveryDeterminant (Λ A) ^ latticeRank Y_L := by
      rw [scalarProdEmb_covol hW_fg, hY_rk, recoveryDeterminant, recovery_first_slope (Λ A) hrank_pos,
        EReal.toReal_coe, ← Real.exp_nat_mul]
      congr 1
      change -(↑d * (scalarUnitMetric (F := F) 2).degree W.val) =
        (↑(moduleRank W.val * d) : ℝ) * -((Λ A).metric.degree W.val / moduleRank W.val)
      have hdeg_eq : (Λ A).metric.degree W.val = (scalarUnitMetric (F := F) 2).degree W.val := by
        change (recoveryWeightMetric publicWeight pos).degree W.val = _
        rw [hmetric_eq]
      rw [hdeg_eq]
      have hs_ne : (moduleRank W.val : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs_pos.ne'
      push_cast
      field_simp [hs_ne]
    have hcovol_le : covolume Y_L ≤ Real.exp (-η * latticeRank Y_L) * Real.sqrt q ^ latticeRank Y_L := by
      rw [hY_covol]
      calc recoveryDeterminant (Λ A) ^ latticeRank Y_L
          ≤ (Real.exp (-η) * Real.sqrt q) ^ latticeRank Y_L :=
            pow_le_pow_left₀ (Real.exp_pos _).le hA _
        _ = Real.exp (-η * latticeRank Y_L) * Real.sqrt q ^ latticeRank Y_L := by
            rw [mul_pow, ← Real.exp_nat_mul, mul_comm (latticeRank Y_L : ℝ) (-η)]
    have hdr_le : (d : ℝ) ≤ latticeRank Y_L := by
      rw [hY_rk]
      exact_mod_cast Nat.le_mul_of_pos_left d hs_pos
    calc Real.exp (η * d)
        ≤ Real.exp (η * latticeRank Y_L) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hdr_le hη.le)
      _ = Real.sqrt q ^ latticeRank Y_L /
            (Real.exp (-η * latticeRank Y_L) * Real.sqrt q ^ latticeRank Y_L) := by
          rw [mul_comm (Real.exp _), div_mul_eq_div_div, div_self (pow_pos hs _).ne',
            one_div, neg_mul, Real.exp_neg, inv_inv]
      _ ≤ Real.sqrt q ^ latticeRank Y_L / covolume Y_L :=
          div_le_div_of_nonneg_left (pow_nonneg hs.le _) hY_lat.covol_pos hcovol_le
      _ ≤ gaussianMass (Real.sqrt q) (Y_L : Set (ScalarProdSpace F 2)) :=
          pow_div_covol_le_gaussianMass hY_lat hs
      _ ≤ gaussianMass (Real.sqrt q) (Λ_L : Set (ScalarProdSpace F 2)) :=
          gaussianMass_mono hΛ_lat hs (imageZ_mono W.property.le) subset_rfl
  -- Step 3: Markov's inequality
  have hmarkov := (mul_meas_ge_le_integral_of_nonneg
    (μ := MLWE.unif (PrimeResidue F q))
    (.of_forall fun _ => gaussianMass_nonneg ..) .of_finite (Real.exp (η * d))).trans hexpect
  have hmono : (MLWE.unif (PrimeResidue F q)).real
      {A | recoveryDeterminant (scalarPublicLattice A) ≤ Real.sqrt q / γ} ≤
      (MLWE.unif (PrimeResidue F q)).real
      {A | Real.exp (η * d) ≤ gaussianMass (Real.sqrt q)
        (imageZ (scalarProdEmb F 2).toAddMonoidHom (Λ A).carrierModule : Set (ScalarProdSpace F 2))} :=
    measureReal_mono hsub
  have hbound : Real.exp (η * d) *
      (MLWE.unif (PrimeResidue F q)).real
        {A | recoveryDeterminant (scalarPublicLattice A) ≤ Real.sqrt q / γ} ≤
      (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) :=
    (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans hmarkov
  have hexp_eq : (Real.exp (η * d))⁻¹ = γ ^ (-(d : ℤ)) := by
    rw [mul_comm η (d : ℝ), Real.exp_nat_mul, Real.exp_log hγ_pos, zpow_neg, zpow_natCast]
  calc (MLWE.unif (PrimeResidue F q)).real
          {A | recoveryDeterminant (scalarPublicLattice A) ≤ Real.sqrt q / γ}
      ≤ (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) / Real.exp (η * d) :=
        (le_div_iff₀' (Real.exp_pos (η * d))).2 hbound
    _ = (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * γ ^ (-(d : ℤ)) := by
        rw [div_eq_mul_inv, hexp_eq]

/-! ## Section 2: Sharp root-discriminant bounds -/

/-- The root discriminant of any subfield of `ℚ(ζ_M)` is at most `M`. -/
theorem cyclotomic_subfield_rootDiscr_le {M : ℕ} [NeZero M]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    (F : IntermediateField ℚ K) :
    scalarRootDiscr F ≤ (M : ℝ) := by
  have hn_pos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hle := cyclotomic_subfield_discr_bound (K := K) (m := M) F
  have hreal : |(NumberField.discr F : ℝ)| ≤ (M : ℝ) ^ Module.finrank ℚ F := by
    exact_mod_cast (show |NumberField.discr F| ≤ (M : ℤ) ^ Module.finrank ℚ F by
      rw [← Int.natCast_natAbs]; exact_mod_cast hle)
  refine (pow_le_pow_iff_left₀ scalarRootDiscr_pos.le (Nat.cast_nonneg M) hn_pos.ne').1 ?_
  rw [scalarRootDiscr_pow]
  exact hreal

/-- When `M = 2 ^ k ≥ 4` is a power of two and `F = K` (i.e. `finrank ℚ F = φ(M)`), the root
discriminant of `F` is at most `φ(M) = M / 2`. -/
theorem cyclotomic_pow2_rootDiscr_le {M : ℕ} [NeZero M] (hM : 3 ≤ M) (h2 : isPow2Nat M = true)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    (F : IntermediateField ℚ K) (hfull : Module.finrank ℚ F = M.totient) :
    scalarRootDiscr F ≤ (M.totient : ℝ) := by
  obtain ⟨k, rfl⟩ := isPow2Nat_iff.mp h2
  have hk2 : 2 ≤ k := by
    by_contra hk
    have : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have htot : (2 ^ k).totient = 2 ^ (k - 1) := by
    rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)]
    simp
  have hpf : (2 ^ k).primeFactors = {2} :=
    Nat.primeFactors_prime_pow (by omega : k ≠ 0) Nat.prime_two
  have hdiscrK : (NumberField.discr K).natAbs = (2 ^ k).totient ^ (2 ^ k).totient := by
    rw [IsCyclotomicExtension.Rat.natAbs_discr (2 ^ k) K, hpf, Finset.prod_singleton]
    have hdiv1 : (2 ^ k).totient / (2 - 1) = (2 ^ k).totient := by simp
    rw [hdiv1]
    have hMsplit : 2 ^ k = 2 * (2 ^ k).totient := by
      rw [htot, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    calc (2 ^ k) ^ (2 ^ k).totient / 2 ^ (2 ^ k).totient
        = (2 * (2 ^ k).totient) ^ (2 ^ k).totient / 2 ^ (2 ^ k).totient := by
            congr 2
      _ = 2 ^ (2 ^ k).totient * (2 ^ k).totient ^ (2 ^ k).totient / 2 ^ (2 ^ k).totient := by
            rw [mul_pow]
      _ = (2 ^ k).totient ^ (2 ^ k).totient :=
            Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide : 0 < 2))
  have hfk1 : Module.finrank F K = 1 := by
    have hmul := Module.finrank_mul_finrank ℚ F K
    rw [IsCyclotomicExtension.Rat.finrank (2 ^ k) K, hfull] at hmul
    have hpos : 0 < (2 ^ k).totient := Nat.totient_pos.mpr (by omega)
    exact Nat.eq_of_mul_eq_mul_left hpos (by simpa [mul_one] using hmul)
  have hdvd : (NumberField.discr F).natAbs ∣ (NumberField.discr K).natAbs := by
    have h := NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)
    rw [hfk1, pow_one] at h
    rw [h]
    exact dvd_mul_left _ _
  have hle : (NumberField.discr F).natAbs ≤ (2 ^ k).totient ^ Module.finrank ℚ F := by
    rw [hfull, ← hdiscrK]
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)) hdvd
  have hn_pos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hreal : |(NumberField.discr F : ℝ)| ≤ ((2 ^ k).totient : ℝ) ^ Module.finrank ℚ F := by
    exact_mod_cast (show |NumberField.discr F| ≤ ((2 ^ k).totient : ℤ) ^ Module.finrank ℚ F by
      rw [← Int.natCast_natAbs]; exact_mod_cast hle)
  refine (pow_le_pow_iff_left₀ scalarRootDiscr_pos.le (Nat.cast_nonneg _) hn_pos.ne').1 ?_
  rw [scalarRootDiscr_pow]
  exact hreal

/-- Unified root-discriminant bound matching `subexpDiscrCap M (finrank ℚ F)`. -/
theorem cyclotomic_subexpDiscrCap_ge {M : ℕ} [NeZero M] (hM : 3 ≤ M)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    (F : IntermediateField ℚ K) :
    scalarRootDiscr F ≤ (subexpDiscrCap M (Module.finrank ℚ F) : ℝ) := by
  unfold subexpDiscrCap
  split_ifs with h
  · exact cyclotomic_pow2_rootDiscr_le hM h.2 F h.1
  · exact cyclotomic_subfield_rootDiscr_le F

/-! ## Section 3: Sharp separation probability, parameter checks, and good-event bounds -/

/-- With `γ_d = 2 ^ ⌈8 / d⌉`, the separation failure probability bound from Lemma 12 is strictly
less than `1 / 16` for every `d ≥ 1`. -/
theorem gammaD_separation_prob_lt {d : ℕ} (hd : 1 ≤ d) :
    (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * (gammaD d : ℝ) ^ (-(d : ℤ)) < 1 / 16 := by
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hconst : (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) < 16 := by linarith
  have hconst_pos : (0 : ℝ) < (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) := by positivity
  have hpow : (256 : ℝ) ≤ (gammaD d : ℝ) ^ d := by
    exact_mod_cast two_fifty_six_le_gammaD_pow hd
  have hinv : (gammaD d : ℝ) ^ (-(d : ℤ)) ≤ 1 / 256 := by
    rw [zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (by norm_num) hpow
  calc (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * (gammaD d : ℝ) ^ (-(d : ℤ))
      ≤ (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * (1 / 256) :=
        mul_le_mul_of_nonneg_left hinv hconst_pos.le
    _ < 16 * (1 / 256) := by linarith
    _ = 1 / 16 := by norm_num

/-- Three-branch modulus parameter checks from eq. (1) of Theorem 1 (`SubexpModulusCond`). -/
theorem subexp_param_checks {M d H q : ℕ} (hM : 3 ≤ M) (hd : 1 ≤ d) (hdm : d ≤ M.totient)
    (hH : 1 ≤ H) (hq : SubexpModulusCond M d H q) :
    d + 1 ≤ q ∧
    4 * (subexpDiscrCap M d : ℝ) ^ 2 ≤ (q : ℝ) ∧
    2 * Real.sqrt (2 * (subexpErrorEnergyCap M d H : ℝ)) ≤
      Real.sqrt (q : ℝ) / (gammaD d : ℝ) ∧
    (d : ℝ) / (q : ℝ) < 1 := by
  have _ := hH
  have hq1 : 8 * (gammaD d) ^ 2 * subexpErrorEnergyCap M d H ≤ q :=
    (le_max_left _ _).trans hq
  have hq2 : 4 * (subexpDiscrCap M d) ^ 2 ≤ q :=
    (le_max_right _ _).trans hq
  have hq_d : d + 1 ≤ q := by
    unfold subexpDiscrCap at hq2
    split_ifs at hq2 with h
    · obtain ⟨hfull, hpow2⟩ := h
      obtain ⟨k, rfl⟩ := isPow2Nat_iff.mp hpow2
      have hk2 : 2 ≤ k := by
        by_contra hk
        have : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have htot : (2 ^ k).totient = 2 ^ (k - 1) := by
        rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)]
        simp
      have htot2 : 2 ≤ (2 ^ k).totient := by
        rw [htot]
        exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      nlinarith
    · have htot_lt : M.totient < M := Nat.totient_lt M (by omega)
      nlinarith
  have hq_D : 4 * (subexpDiscrCap M d : ℝ) ^ 2 ≤ (q : ℝ) := by
    exact_mod_cast hq2
  have h2w : 2 * Real.sqrt (2 * (subexpErrorEnergyCap M d H : ℝ)) ≤
      Real.sqrt (q : ℝ) / (gammaD d : ℝ) := by
    have hγ_pos : (0 : ℝ) < (gammaD d : ℝ) := Nat.cast_pos.2 (gammaD_pos d)
    rw [le_div_iff₀ hγ_pos]
    refine (Real.le_sqrt (by positivity) (Nat.cast_nonneg q)).2 ?_
    have hsq : (2 * Real.sqrt (2 * (subexpErrorEnergyCap M d H : ℝ)) * (gammaD d : ℝ)) ^ 2 =
        8 * (gammaD d : ℝ) ^ 2 * (subexpErrorEnergyCap M d H : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq]
    exact_mod_cast hq1
  have hdq : (d : ℝ) / (q : ℝ) < 1 := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    rw [div_lt_one hq_pos]
    exact_mod_cast (show d < q by omega)
  exact ⟨hq_d, hq_D, h2w, hdq⟩

/-- Sharp distributional good-event bounds under the three-branch modulus condition
`SubexpModulusCond`: the non-unit event `Uᶜ` has probability at most `d / q`, and the bad-lattice
event `U \ G` has probability at most `μ U * (1 / 16)`. -/
theorem subexp_good_event_bounds
    {M H q : ℕ} [NeZero M] [hq : Fact q.Prime]
    (hM : 3 ≤ M) (hH : 1 ≤ H)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    (gs : List (ZMod M)ˣ)
    (hq_cond : SubexpModulusCond M (Module.finrank ℚ (cyclotomicFixedField K gs)) H q)
    {Ω : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a₁ a₂ : Ω → 𝓞 (cyclotomicFixedField K gs)}
    (hLaw : HasLaw (fun ω => (primeReduce (cyclotomicFixedField K gs) q (a₁ ω),
        primeReduce (cyclotomicFixedField K gs) q (a₂ ω)))
      (MLWE.unif (PrimeResidue (cyclotomicFixedField K gs) q ×
        PrimeResidue (cyclotomicFixedField K gs) q)) μ) :
    let F := cyclotomicFixedField K gs
    let d := Module.finrank ℚ F
    let w : ℝ := Real.sqrt (2 * (subexpErrorEnergyCap M d H : ℝ))
    let U : Set Ω := {ω | IsUnit (primeReduce F q (a₁ ω))}
    let G : Set Ω := {ω | 2 * w < recoveryDeterminant (scalarPublicLattice
        (scalarRatio (primeReduce F q (a₁ ω)) (primeReduce F q (a₂ ω))))}
    μ Uᶜ ≤ ENNReal.ofReal ((d : ℝ) / q) ∧
    μ (U \ G) ≤ μ U * (1 / 16 : ℝ≥0∞) := by
  intro F d w U G
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hd1 : 1 ≤ d := Module.finrank_pos
  have hdm : d ≤ M.totient := by
    have hdvd : d ∣ Module.finrank ℚ K :=
      ⟨Module.finrank F K, (Module.finrank_mul_finrank ℚ F K).symm⟩
    rw [IsCyclotomicExtension.Rat.finrank M K] at hdvd
    exact Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) hdvd
  obtain ⟨hq_d, hq_D, h2w, _⟩ := subexp_param_checks hM hd1 hdm hH hq_cond
  have hD : scalarRootDiscr F ≤ (subexpDiscrCap M d : ℝ) := cyclotomic_subexpDiscrCap_ge hM F
  have hγ : (1 : ℝ) < (gammaD d : ℝ) := by
    have h2 : (2 : ℝ) ≤ (gammaD d : ℝ) := by exact_mod_cast gammaD_ge_two hd1
    linarith
  have hprob := gammaD_separation_prob_lt hd1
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
        Real.sqrt q / (gammaD d : ℝ)} := fun A hA => hA.trans h2w
    have hE_real : (MLWE.unif (PrimeResidue F q)).real E ≤ 1 / 16 := by
      calc (MLWE.unif (PrimeResidue F q)).real E
          ≤ (MLWE.unif (PrimeResidue F q)).real
              {A | recoveryDeterminant (scalarPublicLattice A) ≤
                Real.sqrt q / (gammaD d : ℝ)} :=
            measureReal_mono hE_sub (measure_ne_top _ _)
        _ ≤ (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * (gammaD d : ℝ) ^ (-(d : ℤ)) :=
            lemma12_separation hM gs hD hq_D hq_d hγ
        _ ≤ 1 / 16 := hprob.le
    have hE_enn : (MLWE.unif (PrimeResidue F q)) E ≤ (1 / 16 : ℝ≥0∞) := by
      rw [← MeasureTheory.ofReal_measureReal (measure_ne_top _ _)]
      have h16 : (1 / 16 : ℝ≥0∞) = ENNReal.ofReal (1 / 16) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      rw [h16]
      exact ENNReal.ofReal_le_ofReal hE_real
    gcongr

end SubexponentialFiltration
