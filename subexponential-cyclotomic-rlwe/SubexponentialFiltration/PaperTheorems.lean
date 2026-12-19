import SubexponentialFiltration.Complete
import SubexponentialFiltration.BlockEventBound
import SubexponentialFiltration.PackedPlaneGuarantee

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

/-!
# Standalone Paper Theorems

Clean, paper-faithful statements of the main supporting results from the
subexponential cyclotomic RLWE filtration paper:

- `theorem2_exactCanonicalFiltration`: Theorem 2 (`thm:filtration`, `attack.tex`)
- `theorem3_formRoutine` (with `scheduledPlaneEvents_tradeoff` and
  `scheduledPlaneFactor_poly`): Theorem 3 (`thm:form`, `recursion.tex`)
- `proposition1_gainStep` (with `weakPlaneStage_events`):
  Proposition 1 (`prop:gain`, `recursion.tex`)
- `proposition2_fullPlaneOracle` (and `proposition2_packedPlaneOracle`):
  Proposition 2 (`prop:full`, `reconstruction.tex`)
-/

/-- **Theorem 2 (`thm:filtration`, `attack.tex`)**: Exact canonical filtration
at fixed rank in subexponential time `exp(C * sqrt(n * log(2n))) * poly(B)`
and quasipolynomial space `exp(C * log(2n)^2) * poly(B)`. -/
theorem theorem2_exactCanonicalFiltration : ExactCanonicalFiltration :=
  exactCanonicalFiltration

/-- Explicit analytic tradeoff bound for the recursive event count of the
promised form routine at arbitrary block parameter `2 ≤ k ≤ N`. -/
theorem scheduledPlaneEvents_tradeoff :
    ∃ C : ℝ, 0 < C ∧ ∀ {N n m k : ℕ},
      2 ≤ N → n ≤ N → m ≤ 2 * N ^ 2 → 2 ≤ k → k ≤ N →
      (scheduledPlaneEvents N n m k : ℝ) ≤
        Real.exp (C * ((k : ℝ) + ((N : ℝ) / (k : ℝ)) * Real.log (2 * (k : ℝ)) +
          Real.log (2 * (N : ℝ)) ^ 2)) := by
  obtain ⟨c, events⟩ := scheduledPlaneEvents_uniform
  refine ⟨((c + 1 : ℕ) : ℝ) * 250, by positivity, ?_⟩
  intro N n m k hN hn hm hk2 hkN
  let l := Nat.clog 2 (2 * N)
  let q := (2 * N / k + 1) * Nat.clog 2 (k + 1)
  let L := Real.log (2 * (N : ℝ))
  have hseed : seedExponent n m k ≤ 20 * l + 40 + 2 * q := by
    refine (seedExponent_le (n := n) (m := m) (k := k) hN hn hm).trans ?_
    dsimp only [l, q]
    gcongr
  have hev : scheduledPlaneEvents N n m k ≤ 2 ^ (c * (2 * (20 * l + 40 + 2 * q) + 3 * l)) :=
    (events hN hn hm).trans (Nat.pow_le_pow_right (by decide) (by gcongr))
  have kR : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have lq : (l : ℝ) ≤ 3 * L := by
    simpa only [L, l, Nat.cast_mul, Nat.cast_ofNat] using
      clog_le_three_log (a := 2 * N) (b := 2 * N) (by omega) le_rfl
  have logk : (Nat.clog 2 (k + 1) : ℝ) ≤ 3 * Real.log (2 * (k : ℝ)) := by
    simpa using clog_le_three_log (a := k + 1) (b := 2 * k) (by omega) (by omega)
  have divcap : ((2 * N / k : ℕ) : ℝ) ≤ 2 * (N : ℝ) / k := by
    apply (le_div_iff₀ kR).2
    exact_mod_cast (Nat.div_mul_le_self (2 * N) k).trans (Nat.le_refl _)
  have logle : Real.log (2 * (k : ℝ)) ≤ L := Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkN) (by norm_num))
  have qcap : (q : ℝ) ≤ 6 * ((N : ℝ) / k) * Real.log (2 * (k : ℝ)) + 3 * L := by
    dsimp only [q]
    push_cast
    calc
      _ ≤ (2 * (N : ℝ) / k + 1) * (3 * Real.log (2 * (k : ℝ))) :=
        mul_le_mul (by linarith) logk (Nat.cast_nonneg _) (by positivity)
      _ ≤ _ := by rw [mul_div_assoc]; nlinarith only [logle]
  have oneL : 1 ≤ L := by
    have p : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have z := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ 2 * N)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at z
    linarith [Real.log_two_gt_d9]
  have LL : L ≤ L ^ 2 := by
    nlinarith only [oneL, mul_nonneg (sub_nonneg.mpr oneL) (show 0 ≤ L by linarith)]
  have lg : 0 ≤ Real.log (2 * (k : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast show 1 ≤ 2 * k by omega)
  have qN : 0 ≤ ((N : ℝ) / k) * Real.log (2 * (k : ℝ)) := by positivity
  have inner : ((2 * (20 * l + 40 + 2 * q) + 3 * l : ℕ) : ℝ) ≤
      250 * ((k : ℝ) + ((N : ℝ) / k) * Real.log (2 * (k : ℝ)) + L ^ 2) := by
    push_cast
    linarith only [lq, qcap, oneL, LL, kR, qN]
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hc_le : (c : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ c
  have hterm_nn : 0 ≤ (k : ℝ) + ((N : ℝ) / k) * Real.log (2 * (k : ℝ)) + L ^ 2 := by
    positivity
  calc
    (scheduledPlaneEvents N n m k : ℝ)
        ≤ ((2 ^ (c * (2 * (20 * l + 40 + 2 * q) + 3 * l)) : ℕ) : ℝ) := by
          exact_mod_cast hev
    _ = Real.exp (((c * (2 * (20 * l + 40 + 2 * q) + 3 * l) : ℕ) : ℝ) * Real.log 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (((c + 1 : ℕ) : ℝ) * 250 *
          ((k : ℝ) + ((N : ℝ) / k) * Real.log (2 * (k : ℝ)) + L ^ 2)) := by
          apply Real.exp_le_exp.mpr
          refine (mul_le_of_le_one_right (by positivity) hlog2).trans ?_
          rw [Nat.cast_mul]
          calc
            (c : ℝ) * ((2 * (20 * l + 40 + 2 * q) + 3 * l : ℕ) : ℝ)
                ≤ (c : ℝ) * (250 * ((k : ℝ) + ((N : ℝ) / k) * Real.log (2 * (k : ℝ)) + L ^ 2)) :=
                  mul_le_mul_of_nonneg_left inner (Nat.cast_nonneg c)
            _ ≤ ((c + 1 : ℕ) : ℝ) *
                  (250 * ((k : ℝ) + ((N : ℝ) / k) * Real.log (2 * (k : ℝ)) + L ^ 2)) :=
                  mul_le_mul_of_nonneg_right hc_le (by positivity)
            _ = _ := by ring

/-- The promised-form quality parameter `scheduledPlaneFactor N n m k` is
polynomially bounded in `N`, uniformly and independently of `n`, `m`, `k`. -/
theorem scheduledPlaneFactor_poly :
    ∃ (C₀ : ℝ) (d₀ : ℕ), 0 < C₀ ∧ ∀ {N n m k : ℕ}, 2 ≤ N →
      (scheduledPlaneFactor N n m k : ℝ) ≤ C₀ * (N : ℝ) ^ d₀ := by
  refine ⟨(4 : ℝ) ^ (4 * weakGainExponent), 4 * weakGainExponent, by positivity, ?_⟩
  intro N n m k hN
  have hbase : gainDyadicBase N ≤ 4 * N := by
    let l := Nat.clog 2 (2 * N)
    have hl : 1 ≤ l := by
      have hh := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2 * N)
      by_contra! h
      have hz : l = 0 := by omega
      change 2 * N ≤ 2 ^ l at hh
      rw [hz, pow_zero] at hh
      omega
    have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) (by omega : 1 < 2 * N)
    change 2 ^ (l - 1) < 2 * N at hh
    change 2 ^ l ≤ 4 * N
    rw [← Nat.sub_add_cancel hl, pow_succ]
    omega
  have hnat : scheduledPlaneFactor N n m k ≤ 4 ^ (4 * weakGainExponent) * N ^ (4 * weakGainExponent) := by
    calc
      scheduledPlaneFactor N n m k
          ≤ (gainDyadicBase N ^ weakGainExponent) ^ 4 := scheduledPlaneFactor_bound hN
      _ = gainDyadicBase N ^ (4 * weakGainExponent) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (4 * N) ^ (4 * weakGainExponent) := Nat.pow_le_pow_left hbase _
      _ = 4 ^ (4 * weakGainExponent) * N ^ (4 * weakGainExponent) := Nat.mul_pow 4 N _
  exact_mod_cast hnat

/-- **Theorem 3 (`thm:form`, `recursion.tex`)**: Promised form routine
`Form(A₀)` with polynomial quality `A₀ = poly(N)` independent of the block
parameter `2 ≤ k ≤ N`, zero-error soundness on every output, failure
probability `≤ 1/8 < 1/4` under the line-degree promise, and recursive event
bound `≤ exp(C * (k + (N / k) * log(2k) + log(2N)^2))`. -/
theorem theorem3_formRoutine :
    ∃ (C₀ C : ℝ) (d₀ : ℕ), 0 < C₀ ∧ 0 < C ∧
      ∀ {N n m k : ℕ} [NeZero m],
        2 ≤ N → n + 1 ≤ N → m ≤ 2 * N ^ 2 → 2 ≤ k → k ≤ N →
        let A₀ := scheduledPlaneFactor N (n + 1) m k
        IsPow2 (A₀ : ℚ) ∧
        A₀ ≤ (gainDyadicBase N ^ weakGainExponent) ^ 4 ∧
        (A₀ : ℝ) ≤ C₀ * (N : ℝ) ^ d₀ ∧
        (scheduledPlaneEvents N (n + 1) m k : ℝ) ≤
          Real.exp (C * ((k : ℝ) + ((N : ℝ) / (k : ℝ)) * Real.log (2 * (k : ℝ)) +
            Real.log (2 * (N : ℝ)) ^ 2)) ∧
        ∀ {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
          {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
          {θ : Basis (Fin (n + 1)) ℚ F} {T : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ}
          (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n + 1)) ℤ (𝓞 F)) (_hB : ∀ i, (B i : F) = θ i)
          (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n + 1)) ℚ)
          (_cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
          (_short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
          (_hT : IsMultiplicationTable θ T) (one : Fin (n + 1) → ℚ) (_hOne : θ.equivFun.symm one = 1)
          (_v₀ : Place F)
          (U : LatData F (Fin 2)) (x : WrittenLattice (n + 1) 2) (_hx : IsEncodingOf θ x U.lat)
          {X : ℚ}, 1 ≤ X → U.lat.deg ≤ 0 →
          (∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X / 2) →
          let run := scheduledPlane N m k D₀ T one (x, X)
          run.Sure ⊤ (fun out => ∀ H ∈ out, generalFormAccept T x (A₀ : ℚ) X H) ∧
          run.prob gauss (· = none) ≤ 1 / 8 ∧
          run.events (.on ⊤) ≤ (scheduledPlaneEvents N (n + 1) m k : ℝ≥0∞) := by
  obtain ⟨C₀, d₀, hC₀, hpoly⟩ := scheduledPlaneFactor_poly
  obtain ⟨C, hC, htrade⟩ := scheduledPlaneEvents_tradeoff
  refine ⟨C₀, C, d₀, hC₀, hC, ?_⟩
  intro N n m k _ hN hn hm hk2 hkN
  refine ⟨scheduledPlaneFactor_pow N (n + 1) m k,
    scheduledPlaneFactor_bound hN,
    hpoly hN,
    htrade hN hn hm hk2 hkN, ?_⟩
  intro K _ _ _ ζ F _ θ T root B hB D₀ cols short hT one hOne v₀ U x hx X hX deg prom
  exact ⟨scheduledPlane_sound N m k D₀ T one (x, X),
    scheduledPlane_probability hN hn hm root B hB D₀ cols short hT one hOne v₀ U x hx hX deg prom,
    scheduledPlane_events N m k D₀ T one (x, X)⟩

/-- Event-count budget for a single weak-plane improvement stage. -/
noncomputable def weakPlaneStageEvents (n m J : ℕ) : ℕ :=
  let attempts := binaryAttempts J
  attempts * 2 + 1 + 2 * improveEventBudget n m J attempts

theorem weakPlaneStage_events {n N : ℕ}
    (m J A R : ℕ) [NeZero m] (nextA : ℚ) (D₀ : Matrix (Fin N) (Fin (n + 1)) ℚ)
    (T : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ) (one : Fin (n + 1) → ℚ)
    (q : GeneralPlaneRequest (n + 1)) :
    (weakPlaneStage m J A R nextA D₀ T one q).events (.on ⊤) ≤
      (weakPlaneStageEvents (n + 1) m J : ℝ≥0∞) := by
  unfold weakPlaneStage weakPlaneStageEvents
  push_cast
  refine events_andThen ?_ fun H => ?_
  · have ask : ((Alg.ask (S := PlaneBodySig (n + 1)) (.inr q)).bind
        (guardGeneralForm T q.1 (A : ℚ) q.2)).events (.on ⊤) ≤ 1 := by
      unfold guardGeneralForm
      exact events_bind_step (Alg.events_ask _ _)
    exact (events_tries (binaryAttempts J) ask).trans_eq (by rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num])
  · unfold guardGeneralForm
    apply events_bind_step
    let raw := binaryImprove m J A R 18 (binaryAttempts J) D₀ T one q.1 q.2
      (writtenPlaneSeed q.1 H (2 * (A : ℚ) * q.2))
    have sb := Alg.events_subst_le (t := raw) (h := liftShearCall T one) (r := 1)
      (ans := ⊤) (ans' := ⊤) (fun _ _ _ _ => trivial)
      (fun w _ => liftShearCall_events T one w)
    exact sb.trans (by
      rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
      exact mul_le_mul' le_rfl (binaryImprove_events m J A R 18 (binaryAttempts J) D₀ T one q.1 q.2 _))

/-- **Proposition 1 (`prop:gain`, `recursion.tex`)**: Single improvement step
of the promised-form recursion, bundling soundness (`weakPlaneStage_sound`),
failure probability (`weakPlaneStage_probability`), and event count
(`weakPlaneStage_events`). -/
theorem proposition1_gainStep
    {n m J A R : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n + 1)) ℚ F} {T : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n + 1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n + 1)) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (hT : IsMultiplicationTable θ T) (one : Fin (n + 1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n + 1) 2) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hJ : 1 ≤ J) (hR : 1 ≤ R) (dim : R ^ 4 = 2 * J) (large : R ^ 4 ≤ A)
    (Apow : IsPow2 (A : ℚ)) (degree : U.lat.deg ≤ 0)
    {X nextA : ℚ} (hX : 1 ≤ X)
    (basisSpan : Submodule.span ℤ (Set.range fun i u => θ.equivFun.symm (periodParentRows x i u)) =
      U.lat.carrierModule.restrictScalars ℤ)
    (promise : ∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X / 2)
    (L : Laws (generalPlaneSig (n + 1)))
    (seedLaw : ∀ μ ∈ L (x, X), μ.prob {a | ¬ ∃ H ∈ a, generalFormAccept T x (A : ℚ) X H} ≤ 1 / 8)
    (shearLaw : ∀ w : WrittenShearQuery (n + 1), ∀ hw : ValidShear w,
      let plane := decodeShear θ w hw
      (¬ ∃ Y, plane.IsLine Y) → ∀ μ ∈ L (tableWrittenFreePlane T one w, w.2.2),
        μ.prob {a | ¬ ∃ H ∈ a, plane.IsForm (A : ℚ) (H.map θ.equivFun.symm)} ≤ 1 / 8)
    (gain : let b := determinantAmplitude (n + 1) m
            let P := stageCalibration m (n + 1) J b
            let Z := gainRoot P A R
            descentTarget P 18 1 (X * Z) / 2 + 10 / 9 ≤ nextA * X) :
    let stage := weakPlaneStage m J A R nextA D₀ T one (x, X)
    stage.Sure ⊤ (fun out => ∀ h ∈ out, generalFormAccept T x nextA X h) ∧
    stage.prob (gauss.add L) (· = none) ≤ (1 / 8 : ℝ≥0∞) ^ binaryAttempts J + 1 / 8 ∧
    stage.events (.on ⊤) ≤ (weakPlaneStageEvents (n + 1) m J : ℝ≥0∞) :=
  ⟨weakPlaneStage_sound m J A R nextA D₀ T one (x, X) ⊤,
   weakPlaneStage_probability root B hB D₀ cols short hT one hOne U x hx v₀ hJ hR dim large
     Apow degree hX basisSpan promise L seedLaw shearLaw gain,
   weakPlaneStage_events m J A R nextA D₀ T one (x, X)⟩

/-- Concrete packed version of **Proposition 2 (`prop:full`, `reconstruction.tex`)**:
the packed complete plane oracle achieves zero-error soundness at quality
`4 * A₀` on every valid shear query (and at scheduler quality on every
improvement plane query), with failure probability `≤ 1/8 ≤ 1/4`
(success probability `≥ 7/8 ≥ 3/4`). -/
theorem proposition2_packedPlaneOracle (o : SmoothTowerOrigin)
    (v₀ : Place (o.field (weakTowerStage o))) :
    (∀ (w : WrittenShearQuery (weakTowerDegree o)), ValidShear w → 1 ≤ w.1 →
      let s := weakTowerStage o
      let T := o.multiplication s
      let one := o.unit s
      let quality := 4 * (weakInstanceQuality o (weakInstanceDepth o) : ℚ)
      let run := packedPlaneAttempt o w
      run.Sure ⊤ (fun out => ∀ a ∈ out, Sum.elim
        (tablePlaneFormAccept T one quality w) (tablePlaneLineAccept T one w) a) ∧
      run.prob gauss (· = none) ≤ 1 / 8 ∧
      run.prob gauss (· = none) ≤ 1 / 4) ∧
    (∀ {Θ : ℕ} (pol : IsPow2 (Θ : ℚ)) (t : Fin (weakTowerDegree o) → ℚ),
      let run := packedPlaneAttempt o (writtenImprovementPlaneQuery Θ t)
      run.Sure ⊤ (fun out => ∀ a ∈ out, WrittenPlaneReply.Correct (o.rationalBasis (weakTowerStage o))
        Θ pol (primePowerTowerQuality o.conductor (schedulerCap fullPlaneExponent o.conductor) : ℚ) t a) ∧
      run.prob gauss (· = none) ≤ 1 / 8 ∧
      run.prob gauss (· = none) ≤ 1 / 4) := by
  have h18_14 : (1 / 8 : ℝ≥0∞) ≤ 1 / 4 := by
    rw [show (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8) by simp,
        show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by simp]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨fun w valid aspect => ?_, fun pol t => ?_⟩
  · obtain ⟨sure, prob⟩ := packedPlaneAttempt_spec o v₀ w valid aspect
    exact ⟨sure, prob, prob.trans h18_14⟩
  · obtain ⟨sure, prob⟩ := packedPlaneAttempt_correct o v₀ pol t
    exact ⟨sure, prob, prob.trans h18_14⟩

/-- **Proposition 2 (`prop:full`, `reconstruction.tex`)**: Complete plane oracle
`Plane(4 A₀)` combining the arbitrary-block-parameter guarantee
(`fullPlaneAttempt_spec`) and the concrete packed guarantee
(`packedPlaneAttempt_spec` and `packedPlaneAttempt_correct`), with zero-error
soundness and failure probability `≤ 1/8 ≤ 1/4` (success probability `≥ 7/8 ≥ 3/4`). -/
theorem proposition2_fullPlaneOracle :
    (∀ {m n k Θ : ℕ} [NeZero m], 3 ≤ m → n + 1 ≤ m.totient →
      ∀ {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
        {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
        {θ : Basis (Fin (n + 1)) ℚ F} {T : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ}
        (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n + 1)) ℤ (𝓞 F)) (_hB : ∀ i, (B i : F) = θ i)
        (C : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n + 1)) ℤ)
        (_cols : ∀ j, (∑ i, (C i j : K) * ζ ^ i.val) = ((B j : F) : K))
        (_short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
        (_hT : IsMultiplicationTable θ T) (one : Fin (n + 1) → ℚ) (_hOne : θ.equivFun.symm one = 1)
        (_v₀ : Place F) (pol : IsPow2 (Θ : ℚ)) (t : Fin (n + 1) → ℚ),
        let w := writtenImprovementPlaneQuery Θ t
        let run := fullPlaneAttempt m k C T one w
        let quality := (primePowerTowerQuality m (schedulerCap fullPlaneExponent m) : ℚ)
        run.Sure ⊤ (fun o => ∀ a ∈ o, WrittenPlaneReply.Correct θ Θ pol quality t a) ∧
        run.prob gauss (· = none) ≤ 1 / 8 ∧
        run.prob gauss (· = none) ≤ 1 / 4) ∧
    (∀ (o : SmoothTowerOrigin) (_v₀ : Place (o.field (weakTowerStage o))),
      (∀ (w : WrittenShearQuery (weakTowerDegree o)), ValidShear w → 1 ≤ w.1 →
        let s := weakTowerStage o
        let T := o.multiplication s
        let one := o.unit s
        let quality := 4 * (weakInstanceQuality o (weakInstanceDepth o) : ℚ)
        let run := packedPlaneAttempt o w
        run.Sure ⊤ (fun out => ∀ a ∈ out, Sum.elim
          (tablePlaneFormAccept T one quality w) (tablePlaneLineAccept T one w) a) ∧
        run.prob gauss (· = none) ≤ 1 / 8 ∧
        run.prob gauss (· = none) ≤ 1 / 4) ∧
      (∀ {Θ : ℕ} (pol : IsPow2 (Θ : ℚ)) (t : Fin (weakTowerDegree o) → ℚ),
        let run := packedPlaneAttempt o (writtenImprovementPlaneQuery Θ t)
        run.Sure ⊤ (fun out => ∀ a ∈ out, WrittenPlaneReply.Correct (o.rationalBasis (weakTowerStage o))
          Θ pol (primePowerTowerQuality o.conductor (schedulerCap fullPlaneExponent o.conductor) : ℚ) t a) ∧
        run.prob gauss (· = none) ≤ 1 / 8 ∧
        run.prob gauss (· = none) ≤ 1 / 4)) := by
  have h18_14 : (1 / 8 : ℝ≥0∞) ≤ 1 / 4 := by
    rw [show (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8) by simp,
        show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by simp]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine ⟨?_, fun o v₀ => proposition2_packedPlaneOracle o v₀⟩
  intro m n k Θ _ mLarge hn K _ _ _ ζ F _ θ T root B hB C cols short hT one hOne v₀ pol t
  obtain ⟨sure, prob⟩ := fullPlaneAttempt_spec mLarge hn root B hB C cols short hT one hOne v₀ pol t
  exact ⟨sure, prob, prob.trans h18_14⟩

end SubexponentialFiltration
