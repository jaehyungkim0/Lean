import PrimeFiltration.RecoveryWrittenFinish
import PrimeFiltration.SmoothTotientTheorem
import QL.P01.Zero.Around

namespace PrimeFiltration

open QL QL.P01 Crypto ModuleLattices

local notation "Rows" => List (List (List ℤ))

/-- Execute the filtration program on a written query and decode its exact
row encoding, taking the zero word as failure. -/
noncomputable def recoveryWrittenTrial
    (t : ∀ q, Alg runSig (clockSig.Answer q)) (x : SmoothTotientInput) (time : ℕ) :
    Alg runSig (Option Rows) :=
  (t (.on x time)).bind fun output => .pure (output.bind fun z => Common.said z.1)

theorem recoveryWrittenTrial_prompt {Γ : Ctx} {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    {x : Γ.ι → SmoothTotientInput} {time : Γ.ι → ℕ}
    (hx : Poly Γ x) (ht : PolyU Γ time) :
    Long.Prompt Γ fun i => recoveryWrittenTrial t (x i) (time i) := by
  have query := Poly.runQuery_on hx ht
  have said : Poly (Γ.all fun i => BitVec (time i)) fun p => (Common.said p.2.1 : Option Rows) :=
    ProgramTable.poly_said (γ := fun _ => Rows) (.list (.list (.list .int))) ht.weaken .var
  have heard : Poly (Γ.all fun i => Option (BitVec (time i) × ℕ)) fun p =>
      (p.2.1.bind fun z => Common.said z.1 : Option Rows) :=
    Poly.var.option_bind
      (Poly.feed (Γ := Γ) (f := fun i (r : BitVec (time i)) => (Common.said r : Option Rows))
        said (Ctx.Le.refl (Γ := Γ)).ext.ext Poly.var.fst fun _ => trivial)
  exact (runner.served.call (q := fun i => .on (x i) (time i)) query fun _ => trivial).map
    (Poly.feed (Γ := Γ) (f := fun i (o : Option (BitVec (time i) × ℕ)) =>
      (o.bind fun z => Common.said z.1 : Option Rows)) heard
      (Ctx.Le.refl (Γ := Γ)).ext .var fun _ => trivial)

theorem recoveryWrittenTrial_law {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    {x : SmoothTotientInput} {time : ℕ} {cost : ℝ} {good : Rows → Prop}
    (solves : SolvesWithin P (wordsOf x).length x cost good) (clock : cost ≤ time) :
    ∃ μ, (recoveryWrittenTrial t x time).OutLaw μ ∧
      μ none ≤ 1 / 2 ∧ ∀ rows, μ (some rows) ≠ 0 → good rows := by
  obtain ⟨ν, exec, law⟩ := runner.law (.on x time)
  obtain ⟨_, mass, sound⟩ := solves.outputLaw clock law
  exact ⟨_, exec.map _, mass, sound⟩

/-- Execute the two written queries and apply deterministic postprocessing. -/
noncomputable def recoveryWrittenTwoTrials {α : Type}
    (t : ∀ q, Alg runSig (clockSig.Answer q)) (publicQuery augmentedQuery : SmoothTotientInput)
    (publicTime augmentedTime : ℕ) (finish : Option Rows → Option Rows → α) : Alg runSig α :=
  (recoveryWrittenTrial t publicQuery publicTime).bind fun publicRows =>
    (recoveryWrittenTrial t augmentedQuery augmentedTime).bind fun augmentedRows =>
      .pure (finish publicRows augmentedRows)

/-- Every nonfailure result of the paired trial comes from exact filtration
outputs. The finish function also receives the failure cases explicitly. -/
theorem recoveryWrittenTwoTrials_sure {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    {x y : SmoothTotientInput} {p a : ℕ} {tx ty : ℝ} {validX validY : Rows → Prop}
    (sx : SolvesWithin P (wordsOf x).length x tx validX) (cx : tx ≤ p)
    (sy : SolvesWithin P (wordsOf y).length y ty validY) (cy : ty ≤ a)
    {β : Type} (finish : Option Rows → Option Rows → Option β) (good : β → Prop)
    (correct : ∀ pub aug, (∀ r ∈ pub, validX r) → (∀ r ∈ aug, validY r) →
      ∀ v, finish pub aug = some v → good v) :
    (recoveryWrittenTwoTrials t x y p a finish).Sure runLaws.ans
      (fun out => ∀ v, out = some v → good v) := by
  obtain ⟨μ, pub, _, okX⟩ := recoveryWrittenTrial_law runner sx cx
  obtain ⟨ν, aug, _, okY⟩ := recoveryWrittenTrial_law runner sy cy
  unfold recoveryWrittenTwoTrials
  refine pub.sure.bind fun pr hp => ?_
  refine aug.sure.bind fun ar ha => ?_
  refine Alg.Sure.pure (correct pr ar ?_ ?_)
  · intro r hr
    have eq : pr = some r := by simpa only [Option.mem_def] using hr
    exact okX r (eq ▸ (PMF.mem_support_iff _ _).mp hp)
  · intro r hr
    have eq : ar = some r := by simpa only [Option.mem_def] using hr
    exact okY r (eq ▸ (PMF.mem_support_iff _ _).mp ha)

private theorem recoveryPrompt_bind {Γ : Ctx} {α β : Γ.ι → Type}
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

theorem recoveryWrittenTwoTrials_prompt {Γ : Ctx} {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    {x y : Γ.ι → SmoothTotientInput} {p a : Γ.ι → ℕ}
    {α : Γ.ι → Type} [∀ i, Enc (α i)] {f : ∀ i, Option Rows → Option Rows → α i}
    (hx : Poly Γ x) (hy : Poly Γ y) (hp : PolyU Γ p) (ha : PolyU Γ a)
    (finish : Poly ((Γ.all fun _ => Option Rows).all fun _ => Option Rows)
      (fun z => f z.1.1 z.1.2.1 z.2.1)) :
    Long.Prompt Γ fun i => recoveryWrittenTwoTrials t (x i) (y i) (p i) (a i) (f i) := by
  unfold recoveryWrittenTwoTrials
  refine recoveryPrompt_bind (recoveryWrittenTrial_prompt runner hx hp) ?_
  let Δ := Γ.ext (fun _ => Option Rows) (fun i => (recoveryWrittenTrial t (x i) (p i)).Out runLaws.ans)
  have next : Long.Prompt Δ (fun i => recoveryWrittenTrial t (y i.1) (a i.1)) :=
    recoveryWrittenTrial_prompt runner hy.weaken ha.weaken
  refine next.map ?_
  have widened : QL.Poly (Δ.all fun _ => Option Rows) (fun z => f z.1.1 z.1.2.1 z.2.1) :=
    finish.le (Ctx.Le.extMono (fun _ _ _ => trivial)).under
  exact widened.le (Ctx.Le.extMono (fun _ _ _ => trivial))

/-- Schedule both filtration trials using the integer cutoffs of the
checked filtration program. The context must contain room for the clocks. -/
theorem recoveryWrittenClockedPair_prompt
    {Γ : Ctx} {P : Prog Empty Empty}
    {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    (a : ℕ) (c : ℕ × ℕ) {x y : Γ.ι → SmoothTotientInstance}
    {α : Γ.ι → Type} [∀ i, Enc (α i)] {finish : ∀ i, Option Rows → Option Rows → α i}
    (hx : Poly Γ fun i => (x i).input) (hy : Poly Γ fun i => (y i).input)
    (rx : PBd Γ fun i => budget (2^((x i).workRoom a).size) 1)
    (ry : PBd Γ fun i => budget (2^((y i).workRoom a).size) 1)
    (post : Poly ((Γ.all fun _ => Option Rows).all fun _ => Option Rows)
      (fun z => finish z.1.1 z.1.2.1 z.2.1)) :
    Long.Prompt Γ fun i => recoveryWrittenTwoTrials t (x i).input (y i).input
      (budgetTime c (2^((x i).workRoom a).size) 1 (wordsOf (x i).input).length)
      (budgetTime c (2^((y i).workRoom a).size) 1 (wordsOf (y i).input).length)
      (finish i) :=
  recoveryWrittenTwoTrials_prompt runner hx hy
    (smoothTotientInstance_clock_poly a c hx rx hx.un_wordBits)
    (smoothTotientInstance_clock_poly a c hy ry hy.un_wordBits) post

section RecoveryResources

open OneField Real

private def recoveryBudgetBase (m b : ℕ) : ℕ := b^2 * (m.log2+1) + b^4

private theorem recoveryBudgetBase_le_bits (m b : ℕ) :
    recoveryBudgetBase m b ≤ periodSmoothBits m b := by
  unfold recoveryBudgetBase periodSmoothBits
  rw [log2_eq_size_sub_one]
  gcongr
  omega

private theorem recoveryBits_le_budgetBase {m : ℕ} (hm : 0 < m) (b : ℕ) :
    periodSmoothBits m b ≤ 2 * recoveryBudgetBase m b := by
  have sz : m.size = m.log2 + 1 := by
    rw [log2_eq_size_sub_one]
    have := Nat.size_pos.2 hm
    omega
  unfold recoveryBudgetBase periodSmoothBits
  rw [sz]
  nlinarith only [Nat.zero_le (b^2 * m.log2), Nat.zero_le (b^4)]

private theorem recoveryLogTwoLower : (1 / 2 : ℝ) ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith

private theorem recoveryBudget_log (m b : ℕ) :
    log (budget m b) = (recoveryBudgetBase m b : ℝ)^2 * log 2 := by
  simp only [budget, recoveryBudgetBase, Nat.cast_pow, Nat.cast_ofNat, log_pow]

/-- The unary clock workspace of either written query is polynomial in the
binary input's conductor budget, independent of the sample coefficients. -/
theorem recoveryClockRoom_bound (a k : ℕ) :
    ∃ D : ℕ, ∀ (w : SmoothTotientWitness) (b : ℕ),
      w.rank ≤ k → 2 ≤ b → TotientSmooth w.m b →
      let i : SmoothTotientInstance := ⟨w.input,⟨w,rfl⟩⟩
      budget (2^(i.workRoom a).size) 1 ≤ budget w.m b ^ D := by
  obtain ⟨C,Cpos,h⟩ := smoothTotientInstance_clock_bound a k (1,0)
  obtain ⟨D,hD⟩ := exists_nat_ge (8*C)
  refine ⟨D, ?_⟩
  intro w b rank hb smooth i
  have clock := h w b 0 rank hb smooth
  simp only [budgetTime, pow_zero, pow_one, mul_one] at clock
  have base : periodSmoothSize w.m b ≤ 2 * (recoveryBudgetBase w.m b : ℝ) :=
    (periodSmoothSize_le_bits (NeZero.pos w.m)).trans
      (by exact_mod_cast recoveryBits_le_budgetBase (NeZero.pos w.m) b)
  have s : 0 ≤ periodSmoothSize w.m b := (periodSmoothSize_one_le (NeZero.pos w.m) hb).trans' zero_le_one
  have expLe : C * periodSmoothSize w.m b ^ 2 ≤
      (D : ℝ) * ((recoveryBudgetBase w.m b : ℝ)^2 * log 2) := by
    have sq := pow_le_pow_left₀ s base 2
    calc
      _ ≤ 4*C*(recoveryBudgetBase w.m b : ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_left sq Cpos.le]
      _ ≤ ((D : ℝ)/2)*(recoveryBudgetBase w.m b : ℝ)^2 := by
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left recoveryLogTwoLower
          (show 0 ≤ (D : ℝ) * (recoveryBudgetBase w.m b : ℝ)^2 by positivity) using 1 <;> ring
  have positive : 0 < (budget w.m b : ℝ) := by unfold budget; positivity
  have bound : exp (C * periodSmoothSize w.m b ^ 2) ≤ (budget w.m b : ℝ)^D := by
    rw [← Real.exp_log (pow_pos positive D), log_pow, recoveryBudget_log]
    exact exp_le_exp.mpr expLe
  exact_mod_cast clock.trans bound

theorem recoveryDegreeClockRoom_bound (a k : ℕ) :
    ∃ D : ℕ, ∀ (w : SmoothTotientWitness) (b : ℕ),
      w.rank ≤ k → 2 ≤ b → DegreeSmooth (Module.finrank ℚ (cyclotomicFixedField w.K w.generators)) b →
      let i : SmoothTotientInstance := ⟨w.input,⟨w,rfl⟩⟩
      budget (2^(i.workRoom a).size) 1 ≤ budget w.m b ^ D := by
  obtain ⟨C,Cpos,h⟩ := smoothDegreeInstance_clock_bound a k (1,0)
  obtain ⟨D,hD⟩ := exists_nat_ge (8*C)
  refine ⟨D, ?_⟩
  intro w b rank hb smooth i
  have clock := h w b 0 rank hb smooth
  simp only [budgetTime, pow_zero, pow_one, mul_one] at clock
  have base : periodSmoothSize w.m b ≤ 2 * (recoveryBudgetBase w.m b : ℝ) :=
    (periodSmoothSize_le_bits (NeZero.pos w.m)).trans
      (by exact_mod_cast recoveryBits_le_budgetBase (NeZero.pos w.m) b)
  have s : 0 ≤ periodSmoothSize w.m b := (periodSmoothSize_one_le (NeZero.pos w.m) hb).trans' zero_le_one
  have expLe : C * periodSmoothSize w.m b ^ 2 ≤
      (D : ℝ) * ((recoveryBudgetBase w.m b : ℝ)^2 * log 2) := by
    have sq := pow_le_pow_left₀ s base 2
    calc
      _ ≤ 4*C*(recoveryBudgetBase w.m b : ℝ)^2 := by nlinarith only [mul_le_mul_of_nonneg_left sq Cpos.le]
      _ ≤ ((D : ℝ)/2)*(recoveryBudgetBase w.m b : ℝ)^2 := by
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left recoveryLogTwoLower
          (show 0 ≤ (D : ℝ) * (recoveryBudgetBase w.m b : ℝ)^2 by positivity) using 1 <;> ring
  have positive : 0 < (budget w.m b : ℝ) := by unfold budget; positivity
  have bound : exp (C * periodSmoothSize w.m b ^ 2) ≤ (budget w.m b : ℝ)^D := by
    rw [← Real.exp_log (pow_pos positive D), log_pow, recoveryBudget_log]
    exact exp_le_exp.mpr expLe
  exact_mod_cast clock.trans bound

/-- The compiled recovery program's exact integer cutoff is bounded in terms
of the smoothness parameter and original input length. -/
theorem recoveryBudgetTime_le (c : ℕ × ℕ) {m b κ : ℕ} [NeZero m]
    (hb : 2 ≤ b) :
    (budgetTime c m b κ : ℝ) ≤
      exp ((16*(c.1 : ℝ)+64*c.2+1) * periodSmoothSize m b ^ 2)*(1+(κ : ℝ))^c.2 := by
  let S := periodSmoothSize m b
  have s : 1 ≤ S := periodSmoothSize_one_le (NeZero.pos m) hb
  have base : (recoveryBudgetBase m b : ℝ) ≤ 4*S :=
    (by exact_mod_cast recoveryBudgetBase_le_bits m b :
      (recoveryBudgetBase m b : ℝ) ≤ (periodSmoothBits m b : ℝ)).trans
      (periodSmoothBits_le_size (NeZero.pos m))
  have two : log (2 : ℝ) ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have pos : 0 < (budget m b : ℝ) := by unfold budget; positivity
  have cost : (budget m b : ℝ)^c.1 ≤ exp (16*(c.1 : ℝ)*S^2) := by
    rw [← Real.exp_log (pow_pos pos _), log_pow, recoveryBudget_log]
    apply exp_le_exp.mpr
    have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) base 2
    calc
      _ ≤ (c.1 : ℝ) * (recoveryBudgetBase m b : ℝ)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left two
          (show 0 ≤ (c.1 : ℝ) * (recoveryBudgetBase m b : ℝ)^2 by positivity)]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α := ℝ) c.1)]
  have fact : (64 : ℝ)^c.2 ≤ exp ((64*(c.2 : ℝ)+1)*S^2) := by
    rw [← Real.exp_log (by positivity : 0 < (64 : ℝ)^c.2), log_pow]
    apply exp_le_exp.mpr
    calc
      _ ≤ 64*(c.2 : ℝ)+1 := by
        have h := log_le_sub_one_of_pos (show (0:ℝ)<64 by norm_num)
        nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) c.2), Nat.cast_nonneg (α := ℝ) c.2]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ s)
  unfold budgetTime
  push_cast
  rw [mul_pow, ← mul_assoc]
  refine (mul_le_mul (mul_le_mul cost fact (by positivity) (by positivity))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (κ : ℝ) ≤ 1 + κ) _)
    (by positivity) (by positivity)).trans ?_
  rw [← exp_add]
  dsimp [S]
  ring_nf
  exact le_rfl

end RecoveryResources

end PrimeFiltration
