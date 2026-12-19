import PrimeFiltration.RecoveryWrittenInput

namespace PrimeFiltration

open QL QL.P01 Crypto ModuleLattices Matrix Module NumberField OneField
open scoped ENNReal

local notation "Rows" => List (List (List ℤ))

/-! ## General OutLaw probability helpers -/

private theorem tsum_option_ennreal {α : Type} (f : Option α → ℝ≥0∞) :
    (∑' o, f o) = f none + ∑' r, f (some r) := by
  let g : Option α → ℝ≥0∞ := fun o => match o with | none => 0 | some r => f (some r)
  have hsplit : f = fun o => (if o = none then f o else 0) + g o := by
    funext o
    cases o <;> simp [g]
  conv_lhs => rw [hsplit]
  rw [ENNReal.tsum_add, tsum_eq_single none (fun o ho => by simp [ho])]
  simp only [↓reduceIte]
  congr 1
  have hsupp : Function.support g ⊆ Set.range Option.some := by
    intro o ho
    cases o with
    | none => simp [g] at ho
    | some r => exact ⟨r, rfl⟩
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  exact ((Equiv.ofInjective Option.some (Option.some_injective α)).tsum_eq (fun x => g x.1)).symm

private theorem tsum_option_pmf {α : Type} (μ : PMF (Option α)) :
    μ none + ∑' r, μ (some r) = 1 := by
  have h := μ.tsum_coe
  rw [tsum_option_ennreal] at h
  exact h

private theorem outLaw_prob_miss_le {α : Type} {s : Alg runSig (Option α)} {μ : PMF (Option α)}
    {valid : α → Prop} {p : ℝ≥0∞}
    (hs : s.OutLaw μ) (hnone : μ none ≤ p) (hsound : ∀ r, μ (some r) ≠ 0 → valid r) :
    s.prob runLaws (fun o => ¬ ∃ r, o = some r ∧ valid r) ≤ p := by
  classical
  rw [hs.prob, PMF.toOuterMeasure_apply, tsum_option_ennreal]
  have hsome : (∑' r, Set.indicator {o : Option α | ¬ ∃ r', o = some r' ∧ valid r'} (⇑μ) (some r)) = 0 := by
    refine ENNReal.tsum_eq_zero.mpr fun r => ?_
    by_cases h0 : μ (some r) = 0
    · simp [Set.indicator_apply, h0]
    · have hv : valid r := hsound r h0
      have hmem : ¬ (some r ∈ {o : Option α | ¬ ∃ r', o = some r' ∧ valid r'}) := by
        simp [hv]
      exact Set.indicator_of_notMem hmem _
  rw [hsome, add_zero]
  exact (Set.indicator_le_self _ _ _).trans hnone

private theorem outLaw_two_prob_miss_le {α β : Type}
    {s₁ s₂ : Alg runSig (Option α)} {μ ν : PMF (Option α)}
    {validX validY : α → Prop} {p₁ p₂ : ℝ≥0∞}
    (hs₁ : s₁.OutLaw μ) (hm : μ none ≤ p₁) (hvx : ∀ r, μ (some r) ≠ 0 → validX r)
    (hs₂ : s₂.OutLaw ν) (hn : ν none ≤ p₂) (hvy : ∀ r, ν (some r) ≠ 0 → validY r)
    (hp₂ : p₂ ≤ 1)
    (finish : Option α → Option α → Option β) (good : β → Prop)
    (complete : ∀ pr ar, validX pr → validY ar → ∃ v, finish (some pr) (some ar) = some v ∧ good v) :
    (s₁.bind fun pr => s₂.bind fun ar => .pure (finish pr ar)).prob runLaws
      (fun o => ¬ ∃ v, o = some v ∧ good v) ≤ p₁ * (1 - p₂) + p₂ := by
  classical
  let bad : Option β → ℝ≥0∞ := fun o => if ¬ ∃ v, o = some v ∧ good v then 1 else 0
  have hbad_le : ∀ o, bad o ≤ 1 := fun o => by dsimp [bad]; split <;> simp
  have hprob :
      (s₁.bind fun pr => s₂.bind fun ar => .pure (finish pr ar)).prob runLaws
        (fun o => ¬ ∃ v, o = some v ∧ good v) =
      ∑' pr, μ pr * ∑' ar, ν ar * bad (finish pr ar) := by
    rw [Alg.prob_bind, hs₁.wp]
    refine tsum_congr fun pr => congrArg (μ pr * ·) ?_
    rw [Alg.prob_bind_pure, Alg.prob_def, hs₂.wp]
    refine tsum_congr fun ar => ?_
    dsimp [bad]
    split <;> simp_all
  rw [hprob, tsum_option_ennreal]
  have hnone_term :
      μ none * (∑' ar, ν ar * bad (finish none ar)) ≤ μ none := by
    calc
      μ none * (∑' ar, ν ar * bad (finish none ar))
          ≤ μ none * (∑' ar, ν ar * 1) := by
            gcongr
            exact hbad_le _
      _ = μ none := by simp [ν.tsum_coe]
  have hsome_term :
      (∑' r₁, μ (some r₁) * ∑' ar, ν ar * bad (finish (some r₁) ar)) ≤
        (∑' r₁, μ (some r₁)) * ν none := by
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun r₁ => ?_
    by_cases hμ0 : μ (some r₁) = 0
    · simp [hμ0]
    · have hv₁ : validX r₁ := hvx r₁ hμ0
      gcongr
      rw [tsum_option_ennreal]
      have hinner_some : (∑' r₂, ν (some r₂) * bad (finish (some r₁) (some r₂))) = 0 := by
        refine ENNReal.tsum_eq_zero.mpr fun r₂ => ?_
        by_cases hν0 : ν (some r₂) = 0
        · simp [hν0]
        · have hv₂ : validY r₂ := hvy r₂ hν0
          have hc : ∃ v, finish (some r₁) (some r₂) = some v ∧ good v := complete r₁ r₂ hv₁ hv₂
          simp [bad, hc]
      rw [hinner_some, add_zero]
      calc
        ν none * bad (finish (some r₁) none) ≤ ν none * 1 := by gcongr; exact hbad_le _
        _ = ν none := mul_one _
  have hsum := tsum_option_pmf μ
  have halg : μ none + (∑' r₁, μ (some r₁)) * p₂ = μ none * (1 - p₂) + p₂ := by
    calc
      μ none + (∑' r₁, μ (some r₁)) * p₂
          = μ none * ((1 - p₂) + p₂) + (∑' r₁, μ (some r₁)) * p₂ := by
            rw [tsub_add_cancel_of_le hp₂, mul_one]
      _ = μ none * (1 - p₂) + (μ none + ∑' r₁, μ (some r₁)) * p₂ := by
            rw [mul_add, add_assoc, add_mul]
      _ = μ none * (1 - p₂) + p₂ := by rw [hsum, one_mul]
  calc
    μ none * (∑' ar, ν ar * bad (finish none ar)) +
        ∑' r₁, μ (some r₁) * ∑' ar, ν ar * bad (finish (some r₁) ar)
        ≤ μ none + (∑' r₁, μ (some r₁)) * ν none := add_le_add hnone_term hsome_term
    _ ≤ μ none + (∑' r₁, μ (some r₁)) * p₂ := by gcongr
    _ = μ none * (1 - p₂) + p₂ := halg
    _ ≤ p₁ * (1 - p₂) + p₂ := by gcongr

/-! ## 1. Single-trial miss probability -/

theorem recoveryWrittenTrial_prob_miss {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    {x : SmoothTotientInput} {time : ℕ} {cost : ℝ} {valid : Rows → Prop}
    (solves : SolvesWithin P (wordsOf x).length x cost valid) (clock : cost ≤ time) :
    (recoveryWrittenTrial t x time).prob runLaws (fun o => ¬ ∃ r, o = some r ∧ valid r) ≤ 1 / 2 := by
  obtain ⟨μ, hμ, hnone, hsound⟩ := recoveryWrittenTrial_law runner solves clock
  exact outLaw_prob_miss_le hμ hnone hsound

/-! ## 2. Two-trial miss probability -/

theorem recoveryWrittenTwoTrials_prob_miss {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    {x y : SmoothTotientInput} {p a : ℕ} {tx ty : ℝ} {validX validY : Rows → Prop}
    (sx : SolvesWithin P (wordsOf x).length x tx validX) (cx : tx ≤ p)
    (sy : SolvesWithin P (wordsOf y).length y ty validY) (cy : ty ≤ a)
    {β : Type} (finish : Option Rows → Option Rows → Option β) (good : β → Prop)
    (complete : ∀ pr ar, validX pr → validY ar → ∃ v, finish (some pr) (some ar) = some v ∧ good v) :
    (recoveryWrittenTwoTrials t x y p a finish).prob runLaws (fun o => ¬ ∃ v, o = some v ∧ good v) ≤ 3 / 4 := by
  obtain ⟨μ, hμ, hm, hvx⟩ := recoveryWrittenTrial_law runner sx cx
  obtain ⟨ν, hν, hn, hvy⟩ := recoveryWrittenTrial_law runner sy cy
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have hle := outLaw_two_prob_miss_le hμ hm hvx hν hn hvy hhalf finish good complete
  refine hle.trans (le_of_eq ?_)
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [h2, h34, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-! ## 3. Liveness transfer from Alg.prob to outputWeight -/

theorem longRuns_outputWeight_ge {β : Type} [Enc β] {s : Long.Source} {κ T : ℕ} {x : BinaryTree}
    {t : Alg runSig (Option β)} {levels : Set ℕ} {input : List Crypto.Word}
    {W : ℕ} (law : ∀ good : β → Prop, 1 - (t.prob runLaws fun o => ¬ ∃ y, o = some y ∧ good y) ≤
      ENNReal.ofReal (outputWeight s.prog [κ] T input fun r : BitVec W => ∃ y, good y ∧ Says r y))
    {good : β → Prop} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (miss : (t.prob runLaws fun o => ¬ ∃ y, o = some y ∧ good y) ≤ ENNReal.ofReal (1 - p)) :
    p ≤ outputWeight s.prog [κ] T input fun r : BitVec W => ∃ y, good y ∧ Says r y := by
  let _ := x
  let _ := levels
  have _ := hp
  have hε : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hprob : 1 - ENNReal.ofReal (1 - p) ≤
      ENNReal.ofReal (outputWeight s.prog [κ] T input fun r : BitVec W => ∃ y, good y ∧ Says r y) :=
    (tsub_le_tsub_left miss 1).trans (law good)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hε,
    ENNReal.ofReal_le_ofReal_iff (outputWeight_nonneg _)] at hprob
  linarith

/-! ## 4. Liveness for recoveryScalarRun -/

theorem recoveryScalarRun_prob_miss
    (x : RecoveryScalarInput) [NeZero x.conductor]
    {P : Prog Empty Empty} {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    (a : ℕ) (cutoff : ℕ × ℕ)
    (solves : ∀ i : SmoothTotientInstance, ∀ κ : ℕ,
      SolvesWithin P κ i.input (budgetTime cutoff (2^(i.workRoom a).size) 1 κ : ℕ) i.valid)
    (w : x.prepare.isSome = true → SmoothTotientInstance × SmoothTotientInstance)
    (h : x.prepare.isSome = true)
    (queries : (w h).1.input = (x.prepare.get h).2.1 ∧ (w h).2.input = (x.prepare.get h).2.2)
    (good : List ℤ → Prop)
    (complete : ∀ publicRows augmentedRows, (w h).1.valid publicRows → (w h).2.valid augmentedRows →
      ∃ z, recoveryFinishCertifiedScalar x.conductor x.modulus x.generators (x.prepare.get h).1
        (RecoveryScalarInput.coefficients x.conductor.totient x.u₁)
        (x.prepare.get h).2.1 (x.prepare.get h).2.2 x.wx x.wy x.wh publicRows augmentedRows = some z ∧
          good z) :
    (recoveryScalarRun t a cutoff x w).prob runLaws (fun o => ¬ ∃ z, o = some z ∧ good z) ≤ 3 / 4 := by
  unfold recoveryScalarRun
  rw [dite_eq_left h]
  have hs₁ := solves (w h).1 (wordsOf (w h).1.input).length
  have hs₂ := solves (w h).2 (wordsOf (w h).2.input).length
  rw [queries.1] at hs₁
  rw [queries.2] at hs₂
  exact recoveryWrittenTwoTrials_prob_miss runner hs₁ le_rfl hs₂ le_rfl _ good complete

/-! ## 5. Two-trial retry combinator and Corollary 3 liveness -/

private theorem recoveryLivenessPrompt_bind {Γ : Ctx} {α β : Γ.ι → Type}
    [∀ i, Enc (α i)] [∀ i, Enc (β i)]
    {s : ∀ i, Alg runSig (α i)} {k : ∀ i, α i → Alg runSig (β i)}
    (hs : Long.Prompt Γ s)
    (hk : Long.Prompt (Γ.ext α fun i => (s i).Out runLaws.ans) (fun p => k p.1 p.2.1)) :
    Long.Prompt Γ fun i => (s i).bind (k i) := by
  obtain ⟨_, hE, e₁⟩ := hs.events
  obtain ⟨_, hB, _, hp, f₁⟩ := hs.fits
  obtain ⟨_, hF, e₂⟩ := hk.events
  obtain ⟨_, hF, le⟩ := hF.of_ext hs.feas.small
  obtain ⟨_, hC, _, hq, f₂⟩ := hk.fits
  obtain ⟨_, hC, lC⟩ := hC.of_ext hs.feas.small
  obtain ⟨_, hq, lq⟩ := hq.of_ext hs.feas.small
  refine ⟨hs.feas.bind hk.feas, ⟨_, hF.add hE, fun i => ?_⟩, _, hB.max hC, _, hp.max hq, fun i =>
    ((f₁ i).mono fun _ o => o.mono (le_max_left ..) (le_max_left ..)).bind fun a o =>
      (f₂ ⟨i,a,o⟩).mono fun _ o' => o'.mono (le_max_of_le_right (lC i a o)) (le_max_of_le_right (lq i a o))⟩
  rw [Nat.cast_add]
  exact (Alg.wp_le_add (g := 0) (good_runAll 1) fun a o =>
    (e₂ ⟨i,a,o⟩).trans ((Nat.cast_le.2 (le i a o)).trans le_self_add)).trans (add_le_add_right (e₁ i) _)

private theorem recoveryLivenessInstance_input_injective : Function.Injective SmoothTotientInstance.input := by
  intro ⟨q, hq⟩ ⟨r, hr⟩ same
  cases same
  rfl

/-- Execute the filtration program up to two times on a written query,
returning the first successful decoded output. -/
noncomputable def recoveryWrittenRetryTrial
    (t : ∀ q, Alg runSig (clockSig.Answer q)) (x : SmoothTotientInput) (time : ℕ) :
    Alg runSig (Option Rows) :=
  (recoveryWrittenTrial t x time).bind fun r₁ =>
    if r₁.isSome then .pure r₁ else recoveryWrittenTrial t x time

theorem recoveryWrittenRetryTrial_prompt {Γ : Ctx} {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    {x : Γ.ι → SmoothTotientInput} {time : Γ.ι → ℕ}
    (hx : Poly Γ x) (ht : PolyU Γ time) :
    Long.Prompt Γ fun i => recoveryWrittenRetryTrial t (x i) (time i) := by
  unfold recoveryWrittenRetryTrial
  refine recoveryLivenessPrompt_bind (recoveryWrittenTrial_prompt runner hx ht) ?_
  let Δ := Γ.ext (fun _ => Option Rows) fun i => (recoveryWrittenTrial t (x i) (time i)).Out runLaws.ans
  let body (p : Δ.ι) : Alg runSig (Option Rows) :=
    if p.2.1.isSome then .pure p.2.1 else recoveryWrittenTrial t (x p.1) (time p.1)
  have hkeep : Long.Prompt (Δ.sub fun p => p.2.1.isSome = true) (fun q => body q.1) :=
    (Timed.pure Poly.var.weakenSub).congr fun q => by simp [body, q.2]
  have hretry : Long.Prompt (Δ.sub fun p => ¬ (p.2.1.isSome = true)) (fun q => body q.1) :=
    (recoveryWrittenTrial_prompt runner hx.weaken.weakenSub ht.weaken.weakenSub).congr fun q => by
      simp [body, q.2]
  exact (Timed.ite Poly.var.option_isSome.eq_true hkeep hretry).congr fun p => by
    split <;> simp [body, *]

theorem recoveryWrittenRetryTrial_law {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    {x : SmoothTotientInput} {time : ℕ} {cost : ℝ} {good : Rows → Prop}
    (solves : SolvesWithin P (wordsOf x).length x cost good) (clock : cost ≤ time) :
    ∃ μ, (recoveryWrittenRetryTrial t x time).OutLaw μ ∧
      μ none ≤ 1 / 4 ∧ ∀ rows, μ (some rows) ≠ 0 → good rows := by
  obtain ⟨μ, hμ, hnone, hsound⟩ := recoveryWrittenTrial_law runner solves clock
  let k : Option Rows → PMF (Option Rows) := fun r₁ => if r₁.isSome then PMF.pure r₁ else μ
  refine ⟨μ.bind k, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · unfold recoveryWrittenRetryTrial
      exact hμ.event.mono fun _ => False.elim
    · intro f
      unfold recoveryWrittenRetryTrial
      rw [Alg.wp_bind, hμ.wp]
      have hstep : ∀ r₁, (if r₁.isSome then (.pure r₁ : Alg runSig (Option Rows))
          else recoveryWrittenTrial t x time).wp (runLaws.fn 0) 0 f = ∑' y, k r₁ y * f y := by
        intro r₁
        cases r₁ with
        | none =>
          simp only [k, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact hμ.wp f
        | some r =>
          simp only [k, Option.isSome_some, ↓reduceIte]
          change f (some r) = ∑' y, (PMF.pure (some r)) y * f y
          rw [tsum_eq_single (some r)]
          · simp
          · intro y hy
            simp [PMF.pure_apply, hy]
      simp_rw [hstep, ← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun y => ?_
      simp_rw [← mul_assoc]
      rw [ENNReal.tsum_mul_right, PMF.bind_apply]
    · intro y hy
      unfold recoveryWrittenRetryTrial at hy
      obtain ⟨r₁, hr₁, hy₁⟩ := hy
      rw [PMF.mem_support_bind_iff]
      refine ⟨r₁, hμ.sure r₁ hr₁, ?_⟩
      cases r₁ with
      | none =>
        simp only [k, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hy₁ ⊢
        exact hμ.sure y hy₁
      | some r =>
        simp only [k, Option.isSome_some, ↓reduceIte] at hy₁ ⊢
        have heq : y = some r := hy₁
        simp [heq]
  · rw [PMF.bind_apply, tsum_option_ennreal]
    have hsome : (∑' r, μ (some r) * k (some r) none) = 0 := by
      refine ENNReal.tsum_eq_zero.mpr fun r => ?_
      simp [k]
    rw [hsome, add_zero]
    simp only [k, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have h4 : (1 / 2 : ℝ≥0∞) * (1 / 2) = 1 / 4 := by
      have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
      rw [h2, h14, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    exact (mul_le_mul' hnone hnone).trans (le_of_eq h4)
  · intro rows hne
    have hmem : some rows ∈ (μ.bind k).support := (PMF.mem_support_iff _ _).mpr hne
    rw [PMF.mem_support_bind_iff] at hmem
    obtain ⟨r₁, hr₁, hy₁⟩ := hmem
    cases r₁ with
    | none =>
      simp only [k, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hy₁
      exact hsound rows ((PMF.mem_support_iff _ _).mp hy₁)
    | some r =>
      simp only [k, Option.isSome_some, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hy₁
      have heq : rows = r := Option.some.inj hy₁
      subst heq
      exact hsound rows ((PMF.mem_support_iff _ _).mp hr₁)

/-- Execute the two written queries with one retry each and apply deterministic postprocessing. -/
noncomputable def recoveryWrittenTwoRetryTrials {α : Type}
    (t : ∀ q, Alg runSig (clockSig.Answer q)) (publicQuery augmentedQuery : SmoothTotientInput)
    (publicTime augmentedTime : ℕ) (finish : Option Rows → Option Rows → α) : Alg runSig α :=
  (recoveryWrittenRetryTrial t publicQuery publicTime).bind fun publicRows =>
    (recoveryWrittenRetryTrial t augmentedQuery augmentedTime).bind fun augmentedRows =>
      .pure (finish publicRows augmentedRows)

theorem recoveryWrittenTwoRetryTrials_prompt {Γ : Ctx} {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    {x y : Γ.ι → SmoothTotientInput} {p a : Γ.ι → ℕ}
    {α : Γ.ι → Type} [∀ i, Enc (α i)] {f : ∀ i, Option Rows → Option Rows → α i}
    (hx : Poly Γ x) (hy : Poly Γ y) (hp : PolyU Γ p) (ha : PolyU Γ a)
    (finish : Poly ((Γ.all fun _ => Option Rows).all fun _ => Option Rows)
      (fun z => f z.1.1 z.1.2.1 z.2.1)) :
    Long.Prompt Γ fun i => recoveryWrittenTwoRetryTrials t (x i) (y i) (p i) (a i) (f i) := by
  unfold recoveryWrittenTwoRetryTrials
  refine recoveryLivenessPrompt_bind (recoveryWrittenRetryTrial_prompt runner hx hp) ?_
  let Δ := Γ.ext (fun _ => Option Rows) (fun i => (recoveryWrittenRetryTrial t (x i) (p i)).Out runLaws.ans)
  have next : Long.Prompt Δ (fun i => recoveryWrittenRetryTrial t (y i.1) (a i.1)) :=
    recoveryWrittenRetryTrial_prompt runner hy.weaken ha.weaken
  refine next.map ?_
  have widened : QL.Poly (Δ.all fun _ => Option Rows) (fun z => f z.1.1 z.1.2.1 z.2.1) :=
    finish.le (Ctx.Le.extMono (fun _ _ _ => trivial)).under
  exact widened.le (Ctx.Le.extMono (fun _ _ _ => trivial))

theorem recoveryWrittenClockedPairRetry_prompt
    {Γ : Ctx} {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    (a : ℕ) (c : ℕ × ℕ) {x y : Γ.ι → SmoothTotientInstance}
    {α : Γ.ι → Type} [∀ i, Enc (α i)] {finish : ∀ i, Option Rows → Option Rows → α i}
    (hx : Poly Γ fun i => (x i).input) (hy : Poly Γ fun i => (y i).input)
    (rx : PBd Γ fun i => budget (2^((x i).workRoom a).size) 1)
    (ry : PBd Γ fun i => budget (2^((y i).workRoom a).size) 1)
    (post : Poly ((Γ.all fun _ => Option Rows).all fun _ => Option Rows)
      (fun z => finish z.1.1 z.1.2.1 z.2.1)) :
    Long.Prompt Γ fun i => recoveryWrittenTwoRetryTrials t (x i).input (y i).input
      (budgetTime c (2^((x i).workRoom a).size) 1 (wordsOf (x i).input).length)
      (budgetTime c (2^((y i).workRoom a).size) 1 (wordsOf (y i).input).length)
      (finish i) :=
  recoveryWrittenTwoRetryTrials_prompt runner hx hy
    (smoothTotientInstance_clock_poly a c hx rx hx.un_wordBits)
    (smoothTotientInstance_clock_poly a c hy ry hy.un_wordBits) post

theorem recoveryWrittenTwoRetryTrials_sure {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    {x y : SmoothTotientInput} {p a : ℕ} {tx ty : ℝ} {validX validY : Rows → Prop}
    (sx : SolvesWithin P (wordsOf x).length x tx validX) (cx : tx ≤ p)
    (sy : SolvesWithin P (wordsOf y).length y ty validY) (cy : ty ≤ a)
    {β : Type} (finish : Option Rows → Option Rows → Option β) (good : β → Prop)
    (correct : ∀ pub aug, (∀ r ∈ pub, validX r) → (∀ r ∈ aug, validY r) →
      ∀ v, finish pub aug = some v → good v) :
    (recoveryWrittenTwoRetryTrials t x y p a finish).Sure runLaws.ans
      (fun out => ∀ v, out = some v → good v) := by
  obtain ⟨μ, pub, _, okX⟩ := recoveryWrittenRetryTrial_law runner sx cx
  obtain ⟨ν, aug, _, okY⟩ := recoveryWrittenRetryTrial_law runner sy cy
  unfold recoveryWrittenTwoRetryTrials
  refine pub.sure.bind fun pr hp => ?_
  refine aug.sure.bind fun ar ha => ?_
  refine Alg.Sure.pure (correct pr ar ?_ ?_)
  · intro r hr
    have eq : pr = some r := by simpa only [Option.mem_def] using hr
    exact okX r (eq ▸ (PMF.mem_support_iff _ _).mp hp)
  · intro r hr
    have eq : ar = some r := by simpa only [Option.mem_def] using hr
    exact okY r (eq ▸ (PMF.mem_support_iff _ _).mp ha)

theorem recoveryWrittenTwoRetryTrials_prob_miss {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    {x y : SmoothTotientInput} {p a : ℕ} {tx ty : ℝ} {validX validY : Rows → Prop}
    (sx : SolvesWithin P (wordsOf x).length x tx validX) (cx : tx ≤ p)
    (sy : SolvesWithin P (wordsOf y).length y ty validY) (cy : ty ≤ a)
    {β : Type} (finish : Option Rows → Option Rows → Option β) (good : β → Prop)
    (complete : ∀ pr ar, validX pr → validY ar → ∃ v, finish (some pr) (some ar) = some v ∧ good v) :
    (recoveryWrittenTwoRetryTrials t x y p a finish).prob runLaws
      (fun o => ¬ ∃ v, o = some v ∧ good v) ≤ 7 / 16 := by
  obtain ⟨μ, hμ, hm, hvx⟩ := recoveryWrittenRetryTrial_law runner sx cx
  obtain ⟨ν, hν, hn, hvy⟩ := recoveryWrittenRetryTrial_law runner sy cy
  have hquarter : (1 / 4 : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have hle := outLaw_two_prob_miss_le hμ hm hvx hν hn hvy hquarter finish good complete
  refine hle.trans (le_of_eq ?_)
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have h716 : (7 / 16 : ℝ≥0∞) = ENNReal.ofReal (7 / 16) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  rw [h14, h716, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-! ## Raw-sample retry execution -/

/-- Raw-sample execution with one retry per filtration query. A failed normal form
produces failure before making either filtration call. -/
noncomputable def recoveryScalarRetryRun
    (t : ∀ q, Alg runSig (clockSig.Answer q)) (a : ℕ) (cutoff : ℕ × ℕ)
    (x : RecoveryScalarInput) [NeZero x.conductor]
    (w : x.prepare.isSome = true → SmoothTotientInstance × SmoothTotientInstance) :
    Alg runSig (Option (List ℤ)) :=
  if h : x.prepare.isSome = true then
    let result := x.prepare.get h
    let Q := w h
    recoveryWrittenTwoRetryTrials t result.2.1 result.2.2
      (budgetTime cutoff (2^(Q.1.workRoom a).size) 1 (wordsOf result.2.1).length)
      (budgetTime cutoff (2^(Q.2.workRoom a).size) 1 (wordsOf result.2.2).length)
      (fun p q => p.bind fun pub => q.bind fun aug =>
        recoveryFinishCertifiedScalar x.conductor x.modulus x.generators result.1
          (RecoveryScalarInput.coefficients x.conductor.totient x.u₁) result.2.1 result.2.2 x.wx x.wy x.wh pub aug)
  else .pure none

theorem recoveryScalarRetryRun_runs {ι : Type} (x : ι → RecoveryScalarInput)
    [∀ i, NeZero (x i).conductor]
    (large : ∀ i, 2 ≤ (x i).conductor)
    (width : ∀ i, (x i).a₁.length = (x i).conductor.totient)
    {P : Prog Empty Empty} {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    (a : ℕ) (cutoff : ℕ × ℕ)
    (w : ∀ i, (x i).prepare.isSome = true → SmoothTotientInstance × SmoothTotientInstance)
    (wx : ∀ i h, let p := (w i h).1
      p.input = ((x i).prepare.get h).2.1 ∧ p.witness.m = (x i).conductor ∧ p.witness.rank ≤ 3)
    (wy : ∀ i h, let p := (w i h).2
      p.input = ((x i).prepare.get h).2.2 ∧ p.witness.m = (x i).conductor ∧ p.witness.rank ≤ 3) :
    ∃ (s : Long.Source) (c : ℕ × ℕ) (tier : ℕ → BinaryTree → ℕ), ∀ i κ,
      Long.Runs s κ (enc (x i)) (recoveryScalarRetryRun t a cutoff (x i) (w i))
        (budgetTime c (x i).conductor (totientPrimeCap (x i).conductor) κ)
        {tier κ (enc (x i))} := by
  let m i := (x i).conductor
  let b i := totientPrimeCap (m i)
  let raw i := enc (x i)
  let Γ := budgeted m b raw
  let R i := (x i).prepare.isSome = true
  let Δ := Γ.sub R
  have input : Poly Γ x := ⟨.inp,PBd.two_of_two⟩
  have input₀ : Poly (.given raw) x := Poly.given
  have hm₀ := RecoveryScalarInput.conductor_poly input₀ width
  have hb₀ := totientPrimeCap_poly hm₀ large
  have hm := RecoveryScalarInput.conductor_poly input width
  have prep := RecoveryScalarInput.prepare_poly input hm
  have got : Poly Δ fun j => ((x j.1).prepare.get j.2) := prep.weakenSub.option_get
  have hx : Poly Δ fun j => ((w j.1 j.2).1).input :=
    got.snd.fst.congr fun j => (wx j.1 j.2).1.symm
  have hy : Poly Δ fun j => ((w j.1 j.2).2).input :=
    got.snd.snd.congr fun j => (wy j.1 j.2).1.symm
  obtain ⟨D,room⟩ := recoveryClockRoom_bound a 3
  have allowance : PBd Γ fun i => budget (m i) (b i)^D := pbd_budgeted.pow D
  have rooms (u : Δ.ι → SmoothTotientInstance)
      (spec : ∀ j, (u j).witness.m = m j.1 ∧ (u j).witness.rank ≤ 3) :
      PBd Δ fun j => budget (2^((u j).workRoom a).size) 1 := by
    refine allowance.weakenSub.of_le fun j => ?_
    have equality : (⟨(u j).witness.input,⟨(u j).witness,rfl⟩⟩ : SmoothTotientInstance) = u j := by
      apply recoveryLivenessInstance_input_injective
      exact (u j).witness_input
    have sm : TotientSmooth (u j).witness.m (b j.1) :=
      (spec j).1 ▸ totientPrimeCap_smooth (m := m j.1)
    simpa only [equality, (spec j).1] using room (u j).witness (b j.1) (spec j).2
      (totientPrimeCap_two_le _) sm
  let hraw := input.weakenSub (R := R)
  let hm' := hm.weakenSub (R := R)
  let u := RecoveryScalarInput.coefficients_poly (Poly.un_totient hm') hraw.snd.snd.snd.snd.snd.fst
  let finish (j : Δ.ι) (p q : Option Rows) := p.bind fun pub => q.bind fun aug =>
    let I := x j.1
    let result := I.prepare.get j.2
    recoveryFinishCertifiedScalar I.conductor I.modulus I.generators result.1
      (RecoveryScalarInput.coefficients I.conductor.totient I.u₁) result.2.1 result.2.2
      I.wx I.wy I.wh pub aug
  have post : Poly ((Δ.all fun _ => Option Rows).all fun _ => Option Rows)
      (fun z => finish z.1.1 z.1.2.1 z.2.1) := by
    unfold finish
    dsimp only
    apply Poly.var.weaken.option_bind
    apply Poly.var.weaken.option_bind
    exact recoveryFinishCertifiedScalar_poly hm'.weaken.weaken.weaken.weaken
      hraw.snd.fst.weaken.weaken.weaken.weaken hraw.snd.snd.fst.weaken.weaken.weaken.weaken
      got.fst.weaken.weaken.weaken.weaken u.weaken.weaken.weaken.weaken
      got.snd.fst.weaken.weaken.weaken.weaken got.snd.snd.weaken.weaken.weaken.weaken
      hraw.snd.snd.snd.snd.snd.snd.snd.fst.weaken.weaken.weaken.weaken
      hraw.snd.snd.snd.snd.snd.snd.snd.snd.snd.weaken.weaken.weaken.weaken
      hraw.snd.snd.snd.snd.snd.snd.snd.snd.fst.weaken.weaken.weaken.weaken
      Poly.var.weaken Poly.var
  have paired := recoveryWrittenClockedPairRetry_prompt runner a cutoff (finish := finish) hx hy
    (rooms (fun j => (w j.1 j.2).1) fun j => (wx j.1 j.2).2)
    (rooms (fun j => (w j.1 j.2).2) fun j => (wy j.1 j.2).2) post
  have success : Long.Prompt Δ (fun j => recoveryScalarRetryRun t a cutoff (x j.1) (w j.1)) := by
    refine paired.congr fun j => ?_
    rw [recoveryScalarRetryRun, dite_eq_left j.2, (wx j.1 j.2).1, (wy j.1 j.2).1]
  have failure : Long.Prompt (Γ.sub fun i => ¬ R i)
      (fun j => recoveryScalarRetryRun t a cutoff (x j.1) (w j.1)) :=
    (Timed.pure (QL.Poly.const (none : Option (List ℤ)))).congr fun j => by
      rw [recoveryScalarRetryRun, dite_eq_right j.2]
  have prompt : Long.Prompt Γ (fun i => recoveryScalarRetryRun t a cutoff (x i) (w i)) :=
    (Timed.ite prep.option_isSome.eq_true success failure).congr fun i => by split <;> rfl
  have exponent := hm₀.toPoly.budgetExp hb₀.toPoly
  obtain ⟨s,c,tier,run⟩ := prompt.performs_self 1 (fun i => (totientPrimeCap_two_le (m i)).trans' (by decide))
    exponent (fun _ => le_rfl) (fun i => by rw [pow_one]; rfl) exponent.indifferent
  exact ⟨s,c,tier,run⟩

theorem recoveryScalarRetryRun_runs_degree {ι : Type} (x : ι → RecoveryScalarInput)
    [∀ i, NeZero (x i).conductor]
    (_large : ∀ i, 2 ≤ (x i).conductor)
    (width : ∀ i, (x i).a₁.length = (x i).conductor.totient)
    {P : Prog Empty Empty} {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    (a : ℕ) (cutoff : ℕ × ℕ)
    (w : ∀ i, (x i).prepare.isSome = true → SmoothTotientInstance × SmoothTotientInstance)
    (wx : ∀ i h, let p := (w i h).1
      p.input = ((x i).prepare.get h).2.1 ∧ p.witness.m = (x i).conductor ∧ p.witness.rank ≤ 3)
    (wy : ∀ i h, let p := (w i h).2
      p.input = ((x i).prepare.get h).2.2 ∧ p.witness.m = (x i).conductor ∧ p.witness.rank ≤ 3)
    (degrees : ∀ i h,
      finrank ℚ (cyclotomicFixedField (w i h).1.witness.K (w i h).1.witness.generators) =
        writtenFieldDegree (x i).conductor (x i).generators ∧
      finrank ℚ (cyclotomicFixedField (w i h).2.witness.K (w i h).2.witness.generators) =
        writtenFieldDegree (x i).conductor (x i).generators) :
    ∃ (s : Long.Source) (c : ℕ × ℕ) (tier : ℕ → BinaryTree → ℕ), ∀ i κ,
      Long.Runs s κ (enc (x i)) (recoveryScalarRetryRun t a cutoff (x i) (w i))
        (budgetTime c (x i).conductor (writtenFieldPrimeCap (x i).conductor (x i).generators) κ)
        {tier κ (enc (x i))} := by
  let m i := (x i).conductor
  let b i := writtenFieldPrimeCap (m i) (x i).generators
  let raw i := enc (x i)
  let Γ := budgeted m b raw
  let R i := (x i).prepare.isSome = true
  let Δ := Γ.sub R
  have input : Poly Γ x := ⟨.inp,PBd.two_of_two⟩
  have input₀ : Poly (.given raw) x := Poly.given
  have hm₀ := RecoveryScalarInput.conductor_poly input₀ width
  have hb₀ := writtenFieldPrimeCap_poly hm₀ input₀.snd.snd.fst
  have hm := RecoveryScalarInput.conductor_poly input width
  have prep := RecoveryScalarInput.prepare_poly input hm
  have got : Poly Δ fun j => ((x j.1).prepare.get j.2) := prep.weakenSub.option_get
  have hx : Poly Δ fun j => ((w j.1 j.2).1).input :=
    got.snd.fst.congr fun j => (wx j.1 j.2).1.symm
  have hy : Poly Δ fun j => ((w j.1 j.2).2).input :=
    got.snd.snd.congr fun j => (wy j.1 j.2).1.symm
  obtain ⟨D,room⟩ := recoveryDegreeClockRoom_bound a 3
  have allowance : PBd Γ fun i => budget (m i) (b i)^D := pbd_budgeted.pow D
  have rooms (u : Δ.ι → SmoothTotientInstance)
      (spec : ∀ j, (u j).witness.m = m j.1 ∧ (u j).witness.rank ≤ 3 ∧
        finrank ℚ (cyclotomicFixedField (u j).witness.K (u j).witness.generators) =
          writtenFieldDegree (m j.1) (x j.1).generators) :
      PBd Δ fun j => budget (2^((u j).workRoom a).size) 1 := by
    refine allowance.weakenSub.of_le fun j => ?_
    have equality : (⟨(u j).witness.input,⟨(u j).witness,rfl⟩⟩ : SmoothTotientInstance) = u j := by
      apply recoveryLivenessInstance_input_injective
      exact (u j).witness_input
    have sm : DegreeSmooth (finrank ℚ (cyclotomicFixedField (u j).witness.K (u j).witness.generators)) (b j.1) := by
      have pos : 0 < writtenFieldDegree (m j.1) (x j.1).generators :=
        (spec j).2.2 ▸ finrank_pos
      rw [(spec j).2.2]
      exact degreePrimeCap_smooth pos
    simpa only [equality, (spec j).1] using room (u j).witness (b j.1) (spec j).2.1
      (degreePrimeCap_two_le _) sm
  let hraw := input.weakenSub (R := R)
  let hm' := hm.weakenSub (R := R)
  let u := RecoveryScalarInput.coefficients_poly (Poly.un_totient hm') hraw.snd.snd.snd.snd.snd.fst
  let finish (j : Δ.ι) (p q : Option Rows) := p.bind fun pub => q.bind fun aug =>
    let I := x j.1
    let result := I.prepare.get j.2
    recoveryFinishCertifiedScalar I.conductor I.modulus I.generators result.1
      (RecoveryScalarInput.coefficients I.conductor.totient I.u₁) result.2.1 result.2.2
      I.wx I.wy I.wh pub aug
  have post : Poly ((Δ.all fun _ => Option Rows).all fun _ => Option Rows)
      (fun z => finish z.1.1 z.1.2.1 z.2.1) := by
    unfold finish
    dsimp only
    apply Poly.var.weaken.option_bind
    apply Poly.var.weaken.option_bind
    exact recoveryFinishCertifiedScalar_poly hm'.weaken.weaken.weaken.weaken
      hraw.snd.fst.weaken.weaken.weaken.weaken hraw.snd.snd.fst.weaken.weaken.weaken.weaken
      got.fst.weaken.weaken.weaken.weaken u.weaken.weaken.weaken.weaken
      got.snd.fst.weaken.weaken.weaken.weaken got.snd.snd.weaken.weaken.weaken.weaken
      hraw.snd.snd.snd.snd.snd.snd.snd.fst.weaken.weaken.weaken.weaken
      hraw.snd.snd.snd.snd.snd.snd.snd.snd.snd.weaken.weaken.weaken.weaken
      hraw.snd.snd.snd.snd.snd.snd.snd.snd.fst.weaken.weaken.weaken.weaken
      Poly.var.weaken Poly.var
  have paired := recoveryWrittenClockedPairRetry_prompt runner a cutoff (finish := finish) hx hy
    (rooms (fun j => (w j.1 j.2).1) fun j => ⟨(wx j.1 j.2).2.1,(wx j.1 j.2).2.2,(degrees j.1 j.2).1⟩)
    (rooms (fun j => (w j.1 j.2).2) fun j => ⟨(wy j.1 j.2).2.1,(wy j.1 j.2).2.2,(degrees j.1 j.2).2⟩) post
  have success : Long.Prompt Δ (fun j => recoveryScalarRetryRun t a cutoff (x j.1) (w j.1)) := by
    refine paired.congr fun j => ?_
    rw [recoveryScalarRetryRun, dite_eq_left j.2, (wx j.1 j.2).1, (wy j.1 j.2).1]
  have failure : Long.Prompt (Γ.sub fun i => ¬ R i)
      (fun j => recoveryScalarRetryRun t a cutoff (x j.1) (w j.1)) :=
    (Timed.pure (QL.Poly.const (none : Option (List ℤ)))).congr fun j => by
      rw [recoveryScalarRetryRun, dite_eq_right j.2]
  have prompt : Long.Prompt Γ (fun i => recoveryScalarRetryRun t a cutoff (x i) (w i)) :=
    (Timed.ite prep.option_isSome.eq_true success failure).congr fun i => by split <;> rfl
  have exponent := hm₀.toPoly.budgetExp hb₀.toPoly
  obtain ⟨s,c,tier,run⟩ := prompt.performs_self 1 (fun i => (degreePrimeCap_two_le (writtenFieldDegree (m i) (x i).generators)).trans' (by decide))
    exponent (fun _ => le_rfl) (fun i => by rw [pow_one]; rfl) exponent.indifferent
  exact ⟨s,c,tier,run⟩

theorem recoveryScalarRetryRun_sure
    (x : RecoveryScalarInput) [NeZero x.conductor]
    {P : Prog Empty Empty} {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    (a : ℕ) (cutoff : ℕ × ℕ)
    (solves : ∀ i : SmoothTotientInstance, ∀ κ : ℕ,
      SolvesWithin P κ i.input (budgetTime cutoff (2^(i.workRoom a).size) 1 κ : ℕ) i.valid)
    (w : x.prepare.isSome = true → SmoothTotientInstance × SmoothTotientInstance)
    (queries : ∀ h, (w h).1.input = (x.prepare.get h).2.1 ∧ (w h).2.input = (x.prepare.get h).2.2)
    (good : List ℤ → Prop)
    (readout : ∀ h publicRows augmentedRows, (w h).1.valid publicRows → (w h).2.valid augmentedRows →
      ∀ z, recoveryFinishCertifiedScalar x.conductor x.modulus x.generators (x.prepare.get h).1
        (RecoveryScalarInput.coefficients x.conductor.totient x.u₁)
        (x.prepare.get h).2.1 (x.prepare.get h).2.2 x.wx x.wy x.wh publicRows augmentedRows = some z →
          good z) :
    (recoveryScalarRetryRun t a cutoff x w).Sure runLaws.ans (fun o => ∀ z, o = some z → good z) := by
  unfold recoveryScalarRetryRun
  split
  next h =>
    have hs₁ := solves (w h).1 (wordsOf (w h).1.input).length
    have hs₂ := solves (w h).2 (wordsOf (w h).2.input).length
    rw [(queries h).1] at hs₁
    rw [(queries h).2] at hs₂
    refine recoveryWrittenTwoRetryTrials_sure runner hs₁ le_rfl hs₂ le_rfl _ good ?_
    intro pub aug vp va z output
    cases pub with
    | none => simp at output
    | some pr =>
      cases aug with
      | none => simp at output
      | some ar => exact readout h pr ar (vp pr (by simp)) (va ar (by simp)) z output
  next =>
    exact Alg.Sure.pure (fun _ eq => by cases eq)

theorem recoveryScalarRetryRun_prob_miss
    (x : RecoveryScalarInput) [NeZero x.conductor]
    {P : Prog Empty Empty} {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    (a : ℕ) (cutoff : ℕ × ℕ)
    (solves : ∀ i : SmoothTotientInstance, ∀ κ : ℕ,
      SolvesWithin P κ i.input (budgetTime cutoff (2^(i.workRoom a).size) 1 κ : ℕ) i.valid)
    (w : x.prepare.isSome = true → SmoothTotientInstance × SmoothTotientInstance)
    (h : x.prepare.isSome = true)
    (queries : (w h).1.input = (x.prepare.get h).2.1 ∧ (w h).2.input = (x.prepare.get h).2.2)
    (good : List ℤ → Prop)
    (complete : ∀ publicRows augmentedRows, (w h).1.valid publicRows → (w h).2.valid augmentedRows →
      ∃ z, recoveryFinishCertifiedScalar x.conductor x.modulus x.generators (x.prepare.get h).1
        (RecoveryScalarInput.coefficients x.conductor.totient x.u₁)
        (x.prepare.get h).2.1 (x.prepare.get h).2.2 x.wx x.wy x.wh publicRows augmentedRows = some z ∧
          good z) :
    (recoveryScalarRetryRun t a cutoff x w).prob runLaws (fun o => ¬ ∃ z, o = some z ∧ good z) ≤ 7 / 16 := by
  unfold recoveryScalarRetryRun
  rw [dite_eq_left h]
  have hs₁ := solves (w h).1 (wordsOf (w h).1.input).length
  have hs₂ := solves (w h).2 (wordsOf (w h).2.input).length
  rw [queries.1] at hs₁
  rw [queries.2] at hs₂
  exact recoveryWrittenTwoRetryTrials_prob_miss runner hs₁ le_rfl hs₂ le_rfl _ good complete

end PrimeFiltration
