import PrimeFiltration.RecoveryWrittenTheorem

namespace PrimeFiltration

open QL QL.P01 Matrix Module NumberField Crypto OneField

local notation "Rows" => List (List (List ℤ))

/-- Input for Theorem 1: cyclotomic index M, modulus q, subgroup generators J,
two scalar samples (a₁, a₂, u₁, u₂) in ambient cyclotomic power coordinates,
and error coefficient bound H. -/
abbrev RLWEScalarInput :=
  ℕ × ℕ × List ℕ × List ℚ × List ℚ × List ℚ × List ℚ × ℕ

namespace RLWEScalarInput

abbrev conductor (x : RLWEScalarInput) := x.1
abbrev modulus (x : RLWEScalarInput) := x.2.1
abbrev generators (x : RLWEScalarInput) := x.2.2.1
abbrev a₁ (x : RLWEScalarInput) := x.2.2.2.1
abbrev a₂ (x : RLWEScalarInput) := x.2.2.2.2.1
abbrev u₁ (x : RLWEScalarInput) := x.2.2.2.2.2.1
abbrev u₂ (x : RLWEScalarInput) := x.2.2.2.2.2.2.1
abbrev errorBound (x : RLWEScalarInput) := x.2.2.2.2.2.2.2

theorem conductor_poly {Γ : Ctx} {x : Γ.ι → RLWEScalarInput} (hx : Poly Γ x)
    (width : ∀ i, (x i).a₁.length = (x i).conductor.totient) :
    PolyU Γ fun i => (x i).conductor := by
  have ht : PolyU Γ fun i => (x i).conductor.totient :=
    hx.snd.snd.snd.fst.un_length.congr fun i => congrArg UnaryNumber.mk (width i)
  exact PolyU.of_bd hx.fst (((Poly.un_const 2).un_mul (ht.un_pow 2)).bd.of_le fun i =>
    conductor_le_two_totient_sq (x i).conductor)

/-- Embed a Theorem 1 scalar Ring-LWE input into `RecoveryScalarInput` with
exact squared weights `(1, 2 n² M² H², 1)`. -/
noncomputable def toRecoveryScalarInput (x : RLWEScalarInput) [NeZero x.conductor] :
    RecoveryScalarInput :=
  let n := writtenFieldDegree x.conductor x.generators
  let wh : ℚ := (2 * (n * x.conductor * x.errorBound) ^ 2 : ℕ)
  (x.conductor, x.modulus, x.generators, x.a₁, x.a₂, x.u₁, x.u₂, (1 : ℚ), wh, (1 : ℚ))

instance (x : RLWEScalarInput) [NeZero x.conductor] :
    NeZero x.toRecoveryScalarInput.conductor :=
  inferInstanceAs (NeZero x.conductor)

theorem toRecoveryScalarInput_poly {Γ : Ctx} {x : Γ.ι → RLWEScalarInput}
    [∀ i, NeZero (x i).conductor]
    (hx : Poly Γ x) (hm : PolyU Γ fun i => (x i).conductor) :
    Poly Γ fun i => (x i).toRecoveryScalarInput := by
  let hn := (writtenFieldDegree_poly hm hx.snd.snd.fst).toPoly
  let base := (hn.nat_mul hx.fst).nat_mul hx.snd.snd.snd.snd.snd.snd.snd
  let wh : Poly Γ fun i =>
      ((2 * (writtenFieldDegree (x i).conductor (x i).generators *
        (x i).conductor * (x i).errorBound) ^ 2 : ℕ) : ℚ) :=
    ((QL.Poly.const 2).nat_mul (base.nat_mul base)).rat_natCast.congr fun _ => by
      simp [pow_two]
  exact hx.fst.mk (hx.snd.fst.mk (hx.snd.snd.fst.mk (hx.snd.snd.snd.fst.mk
    (hx.snd.snd.snd.snd.fst.mk (hx.snd.snd.snd.snd.snd.fst.mk
      (hx.snd.snd.snd.snd.snd.snd.fst.mk ((QL.Poly.const (1 : ℚ)).mk
        (wh.mk (QL.Poly.const (1 : ℚ))))))))))

end RLWEScalarInput

private theorem oneFiltrationInstance_input_injective :
    Function.Injective SmoothTotientInstance.input := by
  intro ⟨q, hq⟩ ⟨r, hr⟩ same
  cases same
  rfl

/-- One-filtration algorithm for Theorem 1: compute the normal form and invoke
the filtration program ONLY ONCE on the rank-3 augmented lattice `X_{A,u}`
with weights `(1, 2 n² M² H², 1)`, then read out `s = t (u₁ - e₁) mod qR`. -/
noncomputable def rlweOneFiltrationRun
    (t : ∀ q, Alg runSig (clockSig.Answer q)) (a : ℕ) (cutoff : ℕ × ℕ)
    (x : RLWEScalarInput) [NeZero x.conductor]
    (w : (x.toRecoveryScalarInput).prepare.isSome = true → SmoothTotientInstance) :
    Alg runSig (Option (List ℤ)) :=
  if h : (x.toRecoveryScalarInput).prepare.isSome = true then
    let s := x.toRecoveryScalarInput
    let result := s.prepare.get h
    let Q := w h
    (recoveryWrittenTrial t result.2.2
      (budgetTime cutoff (2 ^ (Q.workRoom a).size) 1 (wordsOf result.2.2).length)).bind
      fun aug => .pure (aug.bind fun augRows =>
        recoveryFinishScalar x.conductor x.modulus x.generators result.1
          (RecoveryScalarInput.coefficients x.conductor.totient x.u₁) result.2.2 augRows)
  else .pure none

/-- Uniform worst-case compilation of the one-filtration algorithm under
ambient `TotientSmooth` (`totientPrimeCap`). -/
theorem rlweOneFiltrationRun_runs {ι : Type} (x : ι → RLWEScalarInput)
    [∀ i, NeZero (x i).conductor]
    (large : ∀ i, 2 ≤ (x i).conductor)
    (width : ∀ i, (x i).a₁.length = (x i).conductor.totient)
    {P : Prog Empty Empty} {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    (a : ℕ) (cutoff : ℕ × ℕ)
    (w : ∀ i, (x i).toRecoveryScalarInput.prepare.isSome = true → SmoothTotientInstance)
    (wy : ∀ i h, let p := w i h
      p.input = ((x i).toRecoveryScalarInput.prepare.get h).2.2 ∧
      p.witness.m = (x i).conductor ∧ p.witness.rank ≤ 3) :
    ∃ (s : Long.Source) (c : ℕ × ℕ) (tier : ℕ → BinaryTree → ℕ), ∀ i κ,
      Long.Runs s κ (enc (x i)) (rlweOneFiltrationRun t a cutoff (x i) (w i))
        (budgetTime c (x i).conductor (totientPrimeCap (x i).conductor) κ)
        {tier κ (enc (x i))} := by
  let m i := (x i).conductor
  let b i := totientPrimeCap (m i)
  let raw i := enc (x i)
  let Γ := budgeted m b raw
  let R i := (x i).toRecoveryScalarInput.prepare.isSome = true
  let Δ := Γ.sub R
  have input : Poly Γ x := ⟨.inp, PBd.two_of_two⟩
  have input₀ : Poly (.given raw) x := Poly.given
  have hm₀ := RLWEScalarInput.conductor_poly input₀ width
  have hb₀ := totientPrimeCap_poly hm₀ large
  have hm := RLWEScalarInput.conductor_poly input width
  have hrec := RLWEScalarInput.toRecoveryScalarInput_poly input hm
  have prep := RecoveryScalarInput.prepare_poly hrec hm
  have got : Poly Δ fun j => ((x j.1).toRecoveryScalarInput.prepare.get j.2) :=
    prep.weakenSub.option_get
  have hy : Poly Δ fun j => (w j.1 j.2).input :=
    got.snd.snd.congr fun j => (wy j.1 j.2).1.symm
  obtain ⟨D, room⟩ := recoveryClockRoom_bound a 3
  have allowance : PBd Γ fun i => budget (m i) (b i) ^ D := pbd_budgeted.pow D
  have roomY : PBd Δ fun j => budget (2 ^ ((w j.1 j.2).workRoom a).size) 1 := by
    refine allowance.weakenSub.of_le fun j => ?_
    have equality :
        (⟨(w j.1 j.2).witness.input, ⟨(w j.1 j.2).witness, rfl⟩⟩ : SmoothTotientInstance) =
          w j.1 j.2 := by
      apply oneFiltrationInstance_input_injective
      exact (w j.1 j.2).witness_input
    have sm : TotientSmooth (w j.1 j.2).witness.m (b j.1) :=
      (wy j.1 j.2).2.1 ▸ totientPrimeCap_smooth (m := m j.1)
    simpa only [equality, (wy j.1 j.2).2.1] using room (w j.1 j.2).witness (b j.1)
      (wy j.1 j.2).2.2 (totientPrimeCap_two_le _) sm
  let hraw := input.weakenSub (R := R)
  let hm' := hm.weakenSub (R := R)
  let u := RecoveryScalarInput.coefficients_poly (Poly.un_totient hm')
    hraw.snd.snd.snd.snd.snd.fst
  let finish (j : Δ.ι) (aug : Option Rows) : Option (List ℤ) :=
    aug.bind fun augRows =>
      let I := x j.1
      let result := I.toRecoveryScalarInput.prepare.get j.2
      recoveryFinishScalar I.conductor I.modulus I.generators result.1
        (RecoveryScalarInput.coefficients I.conductor.totient I.u₁) result.2.2 augRows
  have post : Poly (Δ.all fun _ => Option Rows) (fun z => finish z.1 z.2.1) := by
    unfold finish
    dsimp only
    apply Poly.var.option_bind
    exact recoveryFinishScalar_poly hm'.weaken.weaken
      hraw.snd.fst.weaken.weaken hraw.snd.snd.fst.weaken.weaken
      got.fst.weaken.weaken u.weaken.weaken got.snd.snd.weaken.weaken Poly.var
  have trial : Long.Prompt Δ fun j =>
      recoveryWrittenTrial t (w j.1 j.2).input
        (budgetTime cutoff (2 ^ ((w j.1 j.2).workRoom a).size) 1 (wordsOf (w j.1 j.2).input).length) :=
    recoveryWrittenTrial_prompt runner hy
      (smoothTotientInstance_clock_poly a cutoff hy roomY hy.un_wordBits)
  have mapped := trial.map (f := finish) (post.le (Ctx.Le.extMono (fun _ _ _ => trivial)))
  have success : Long.Prompt Δ (fun j => rlweOneFiltrationRun t a cutoff (x j.1) (w j.1)) := by
    refine mapped.congr fun j => ?_
    rw [rlweOneFiltrationRun, dite_eq_left j.2, (wy j.1 j.2).1]
  have failure : Long.Prompt (Γ.sub fun i => ¬ R i)
      (fun j => rlweOneFiltrationRun t a cutoff (x j.1) (w j.1)) :=
    (Timed.pure (QL.Poly.const (none : Option (List ℤ)))).congr fun j => by
      rw [rlweOneFiltrationRun, dite_eq_right j.2]
  have prompt : Long.Prompt Γ (fun i => rlweOneFiltrationRun t a cutoff (x i) (w i)) :=
    (Timed.ite prep.option_isSome.eq_true success failure).congr fun i => by split <;> rfl
  have exponent := hm₀.toPoly.budgetExp hb₀.toPoly
  obtain ⟨s, c, tier, run⟩ := prompt.performs_self 1
    (fun i => (totientPrimeCap_two_le (m i)).trans' (by decide))
    exponent (fun _ => le_rfl) (fun i => by rw [pow_one]; rfl) exponent.indifferent
  exact ⟨s, c, tier, run⟩

/-- Uniform worst-case compilation of the one-filtration algorithm under
intrinsic `DegreeSmooth` (`writtenFieldPrimeCap`). -/
theorem rlweOneFiltrationRun_runs_degree {ι : Type} (x : ι → RLWEScalarInput)
    [∀ i, NeZero (x i).conductor]
    (_large : ∀ i, 2 ≤ (x i).conductor)
    (width : ∀ i, (x i).a₁.length = (x i).conductor.totient)
    {P : Prog Empty Empty} {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    (a : ℕ) (cutoff : ℕ × ℕ)
    (w : ∀ i, (x i).toRecoveryScalarInput.prepare.isSome = true → SmoothTotientInstance)
    (wy : ∀ i h, let p := w i h
      p.input = ((x i).toRecoveryScalarInput.prepare.get h).2.2 ∧
      p.witness.m = (x i).conductor ∧ p.witness.rank ≤ 3)
    (degrees : ∀ i h,
      finrank ℚ (cyclotomicFixedField (w i h).witness.K (w i h).witness.generators) =
        writtenFieldDegree (x i).conductor (x i).generators) :
    ∃ (s : Long.Source) (c : ℕ × ℕ) (tier : ℕ → BinaryTree → ℕ), ∀ i κ,
      Long.Runs s κ (enc (x i)) (rlweOneFiltrationRun t a cutoff (x i) (w i))
        (budgetTime c (x i).conductor (writtenFieldPrimeCap (x i).conductor (x i).generators) κ)
        {tier κ (enc (x i))} := by
  let m i := (x i).conductor
  let b i := writtenFieldPrimeCap (m i) (x i).generators
  let raw i := enc (x i)
  let Γ := budgeted m b raw
  let R i := (x i).toRecoveryScalarInput.prepare.isSome = true
  let Δ := Γ.sub R
  have input : Poly Γ x := ⟨.inp, PBd.two_of_two⟩
  have input₀ : Poly (.given raw) x := Poly.given
  have hm₀ := RLWEScalarInput.conductor_poly input₀ width
  have hb₀ := writtenFieldPrimeCap_poly hm₀ input₀.snd.snd.fst
  have hm := RLWEScalarInput.conductor_poly input width
  have hrec := RLWEScalarInput.toRecoveryScalarInput_poly input hm
  have prep := RecoveryScalarInput.prepare_poly hrec hm
  have got : Poly Δ fun j => ((x j.1).toRecoveryScalarInput.prepare.get j.2) :=
    prep.weakenSub.option_get
  have hy : Poly Δ fun j => (w j.1 j.2).input :=
    got.snd.snd.congr fun j => (wy j.1 j.2).1.symm
  obtain ⟨D, room⟩ := recoveryDegreeClockRoom_bound a 3
  have allowance : PBd Γ fun i => budget (m i) (b i) ^ D := pbd_budgeted.pow D
  have roomY : PBd Δ fun j => budget (2 ^ ((w j.1 j.2).workRoom a).size) 1 := by
    refine allowance.weakenSub.of_le fun j => ?_
    have equality :
        (⟨(w j.1 j.2).witness.input, ⟨(w j.1 j.2).witness, rfl⟩⟩ : SmoothTotientInstance) =
          w j.1 j.2 := by
      apply oneFiltrationInstance_input_injective
      exact (w j.1 j.2).witness_input
    have sm : DegreeSmooth
        (finrank ℚ (cyclotomicFixedField (w j.1 j.2).witness.K (w j.1 j.2).witness.generators))
        (b j.1) := by
      have pos : 0 < writtenFieldDegree (m j.1) (x j.1).generators :=
        (degrees j.1 j.2) ▸ finrank_pos
      rw [degrees j.1 j.2]
      exact degreePrimeCap_smooth pos
    simpa only [equality, (wy j.1 j.2).2.1] using room (w j.1 j.2).witness (b j.1)
      (wy j.1 j.2).2.2 (degreePrimeCap_two_le _) sm
  let hraw := input.weakenSub (R := R)
  let hm' := hm.weakenSub (R := R)
  let u := RecoveryScalarInput.coefficients_poly (Poly.un_totient hm')
    hraw.snd.snd.snd.snd.snd.fst
  let finish (j : Δ.ι) (aug : Option Rows) : Option (List ℤ) :=
    aug.bind fun augRows =>
      let I := x j.1
      let result := I.toRecoveryScalarInput.prepare.get j.2
      recoveryFinishScalar I.conductor I.modulus I.generators result.1
        (RecoveryScalarInput.coefficients I.conductor.totient I.u₁) result.2.2 augRows
  have post : Poly (Δ.all fun _ => Option Rows) (fun z => finish z.1 z.2.1) := by
    unfold finish
    dsimp only
    apply Poly.var.option_bind
    exact recoveryFinishScalar_poly hm'.weaken.weaken
      hraw.snd.fst.weaken.weaken hraw.snd.snd.fst.weaken.weaken
      got.fst.weaken.weaken u.weaken.weaken got.snd.snd.weaken.weaken Poly.var
  have trial : Long.Prompt Δ fun j =>
      recoveryWrittenTrial t (w j.1 j.2).input
        (budgetTime cutoff (2 ^ ((w j.1 j.2).workRoom a).size) 1 (wordsOf (w j.1 j.2).input).length) :=
    recoveryWrittenTrial_prompt runner hy
      (smoothTotientInstance_clock_poly a cutoff hy roomY hy.un_wordBits)
  have mapped := trial.map (f := finish) (post.le (Ctx.Le.extMono (fun _ _ _ => trivial)))
  have success : Long.Prompt Δ (fun j => rlweOneFiltrationRun t a cutoff (x j.1) (w j.1)) := by
    refine mapped.congr fun j => ?_
    rw [rlweOneFiltrationRun, dite_eq_left j.2, (wy j.1 j.2).1]
  have failure : Long.Prompt (Γ.sub fun i => ¬ R i)
      (fun j => rlweOneFiltrationRun t a cutoff (x j.1) (w j.1)) :=
    (Timed.pure (QL.Poly.const (none : Option (List ℤ)))).congr fun j => by
      rw [rlweOneFiltrationRun, dite_eq_right j.2]
  have prompt : Long.Prompt Γ (fun i => rlweOneFiltrationRun t a cutoff (x i) (w i)) :=
    (Timed.ite prep.option_isSome.eq_true success failure).congr fun i => by split <;> rfl
  have exponent := hm₀.toPoly.budgetExp hb₀.toPoly
  obtain ⟨s, c, tier, run⟩ := prompt.performs_self 1
    (fun i => (degreePrimeCap_two_le (writtenFieldDegree (m i) (x i).generators)).trans' (by decide))
    exponent (fun _ => le_rfl) (fun i => by rw [pow_one]; rfl) exponent.indifferent
  exact ⟨s, c, tier, run⟩

/-- Zero-error and `≥ 1/2` liveness of the single-filtration algorithm whenever
normal-form preparation succeeds and every valid augmented filtration yields
a good secret. -/
theorem rlweOneFiltrationRun_noError
    (x : RLWEScalarInput) [NeZero x.conductor]
    {P : Prog Empty Empty} {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    (a : ℕ) (cutoff : ℕ × ℕ)
    (solves : ∀ i : SmoothTotientInstance, ∀ κ : ℕ,
      SolvesWithin P κ i.input (budgetTime cutoff (2 ^ (i.workRoom a).size) 1 κ : ℕ) i.valid)
    (w : (x.toRecoveryScalarInput).prepare.isSome = true → SmoothTotientInstance)
    (h : (x.toRecoveryScalarInput).prepare.isSome = true)
    (query : (w h).input = (x.toRecoveryScalarInput.prepare.get h).2.2)
    (good : List ℤ → Prop)
    (readout : ∀ augRows, (w h).valid augRows →
      ∃ z, recoveryFinishScalar x.conductor x.modulus x.generators
        (x.toRecoveryScalarInput.prepare.get h).1
        (RecoveryScalarInput.coefficients x.conductor.totient x.u₁)
        (x.toRecoveryScalarInput.prepare.get h).2.2 augRows = some z ∧ good z) :
    NoError (rlweOneFiltrationRun t a cutoff x w) good := by
  rw [rlweOneFiltrationRun, dite_eq_left h]
  have hs := solves (w h) (wordsOf (w h).input).length
  rw [query] at hs
  obtain ⟨μ, exec, mass, ok⟩ := recoveryWrittenTrial_law runner hs le_rfl
  let g : Option Rows → Option (List ℤ) := fun aug =>
    aug.bind fun augRows =>
      recoveryFinishScalar x.conductor x.modulus x.generators
        (x.toRecoveryScalarInput.prepare.get h).1
        (RecoveryScalarInput.coefficients x.conductor.totient x.u₁)
        (x.toRecoveryScalarInput.prepare.get h).2.2 augRows
  have whole := exec.map g
  refine ⟨?_, ?_⟩
  · intro o ho z eq
    obtain ⟨aug, occurs, same⟩ := (PMF.mem_support_map_iff _ _ _).mp (whole.sure o ho)
    cases aug with
    | none =>
      simp [g] at same
      rw [← same] at eq
      cases eq
    | some augRows =>
      have hv : (w h).valid augRows := ok augRows ((PMF.mem_support_iff _ _).mp occurs)
      obtain ⟨z', hz', hgood⟩ := readout augRows hv
      simp only [g, Option.bind_some] at same
      rw [hz'] at same
      rw [← same] at eq
      exact Option.some.inj eq ▸ hgood
  · refine (whole.prob (· = none)).trans_le ?_
    change (μ.map g).toOuterMeasure {none} ≤ 1 / 2
    rw [PMF.toOuterMeasure_apply_singleton]
    refine le_trans ?_ mass
    rw [PMF.map_apply]
    refine (ENNReal.tsum_le_tsum (g := fun a => if a = none then μ a else 0) ?_).trans ?_
    · intro aug
      cases aug with
      | none => simp [g]
      | some augRows =>
        by_cases hμ : μ (some augRows) = 0
        · simp [hμ]
        · obtain ⟨z, hz, _⟩ := readout augRows (ok augRows hμ)
          simp [g, hz]
    · simp

theorem rlweScalarBudget_bitSize (x : RLWEScalarInput) [NeZero x.conductor]
    (c : ℕ × ℕ) {b : ℕ} (hb : 2 ≤ b) (smooth : TotientSmooth x.conductor b) :
    (budgetTime c x.conductor (totientPrimeCap x.conductor) (wordsOf x).length : ℝ) ≤
      Real.exp ((16 * (c.1 : ℝ) + 64 * c.2 + 1) * periodSmoothSize x.conductor b ^ 2) *
        (1 + (bitSize x : ℝ)) ^ c.2 := by
  refine (recoveryBudgetTime_le c (totientPrimeCap_two_le _)).trans ?_
  gcongr
  · exact zero_le_one.trans
      (periodSmoothSize_one_le (NeZero.pos x.conductor) (totientPrimeCap_two_le _))
  · exact periodSmoothSize_mono (NeZero.pos x.conductor) (totientPrimeCap_le hb smooth)
  · exact length_wordsOf_le_bitSize x

theorem rlweScalarDegreeBudget_bitSize (x : RLWEScalarInput) [NeZero x.conductor]
    (c : ℕ × ℕ) {b : ℕ} (hb : 2 ≤ b)
    (smooth : DegreeSmooth (writtenFieldDegree x.conductor x.generators) b) :
    (budgetTime c x.conductor (writtenFieldPrimeCap x.conductor x.generators) (wordsOf x).length : ℝ) ≤
      Real.exp ((16 * (c.1 : ℝ) + 64 * c.2 + 1) * periodSmoothSize x.conductor b ^ 2) *
        (1 + (bitSize x : ℝ)) ^ c.2 := by
  refine (recoveryBudgetTime_le c (degreePrimeCap_two_le _)).trans ?_
  gcongr
  · exact zero_le_one.trans
      (periodSmoothSize_one_le (NeZero.pos x.conductor) (degreePrimeCap_two_le _))
  · exact periodSmoothSize_mono (NeZero.pos x.conductor) (degreePrimeCap_le hb smooth)
  · exact length_wordsOf_le_bitSize x

/-- A scalar Ring-LWE instance for Theorem 1: two samples in a cyclotomic
subfield `F = ℚ(ζ_m)^G`, modulus `q ≥ 2`, and error bound `H ≥ 1`. -/
structure RLWEOriginalScalar where
  m : ℕ
  large : 2 ≤ m
  K : Type
  [field : Field K]
  [number : NumberField K]
  [cycl : IsCyclotomicExtension {m} ℚ K]
  [nonzero : NeZero m]
  ζ : K
  root : IsPrimitiveRoot ζ m
  gs : List (ZMod m)ˣ
  q : ℕ
  modulus : 2 ≤ q
  a₁ : 𝓞 (cyclotomicFixedField K gs)
  a₂ : 𝓞 (cyclotomicFixedField K gs)
  u₁ : 𝓞 (cyclotomicFixedField K gs)
  u₂ : 𝓞 (cyclotomicFixedField K gs)
  e₁ : 𝓞 (cyclotomicFixedField K gs)
  e₂ : 𝓞 (cyclotomicFixedField K gs)
  secret : PrimeResidue (cyclotomicFixedField K gs) q
  first : primeReduce _ q u₁ = primeReduce _ q a₁ * secret + primeReduce _ q e₁
  second : primeReduce _ q u₂ = primeReduce _ q a₂ * secret + primeReduce _ q e₂
  H : ℕ
  hH : 1 ≤ H

attribute [instance] RLWEOriginalScalar.field RLWEOriginalScalar.number
  RLWEOriginalScalar.cycl RLWEOriginalScalar.nonzero

namespace RLWEOriginalScalar

variable (I : RLWEOriginalScalar)

noncomputable abbrev F := cyclotomicFixedField I.K I.gs

/-- The written Theorem 1 input `(M, q, J, a₁, a₂, u₁, u₂, H)`. -/
noncomputable def input : RLWEScalarInput :=
  let write (x : 𝓞 I.F) := ambientPowerCoords I.root (((x : I.F) : I.K))
  (I.m, I.q, I.gs.map fun g => g.val.val, write I.a₁, write I.a₂, write I.u₁, write I.u₂, I.H)

instance : NeZero I.input.conductor := inferInstanceAs (NeZero I.m)

theorem input_width : I.input.a₁.length = I.m.totient := by
  change (List.ofFn fun j => (I.root.powerBasis ℚ).basis.repr
    (((I.a₁ : I.F) : I.K)) j).length = _
  rw [List.length_ofFn]
  exact (I.root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank I.m I.K)

theorem input_degree : writtenFieldDegree I.input.conductor I.input.generators = finrank ℚ I.F :=
  writtenFieldDegree_eq I.root I.gs

/-- Associated `RecoveryOriginalScalar` with Theorem 1 weights
`wx = 1`, `wh = 2 n² M² H²`, `wy = 1`. -/
noncomputable def toRecoveryOriginalScalar : RecoveryOriginalScalar where
  m := I.m
  large := I.large
  K := I.K
  ζ := I.ζ
  root := I.root
  gs := I.gs
  q := I.q
  modulus := I.modulus
  a₁ := I.a₁
  a₂ := I.a₂
  u₁ := I.u₁
  u₂ := I.u₂
  e₁ := I.e₁
  e₂ := I.e₂
  secret := I.secret
  first := I.first
  second := I.second
  wx := 1
  wh := (2 * (finrank ℚ I.F * I.m * I.H) ^ 2 : ℕ)
  wy := 1
  hx := zero_lt_one
  hh := by
    have hdeg : 0 < finrank ℚ I.F := Module.finrank_pos
    have hm : 0 < I.m := by have := I.large; omega
    have hH : 0 < I.H := by have := I.hH; omega
    exact_mod_cast (show 0 < 2 * (finrank ℚ I.F * I.m * I.H) ^ 2 by positivity)
  hy := zero_lt_one

theorem toRecoveryScalarInput_eq :
    I.input.toRecoveryScalarInput = I.toRecoveryOriginalScalar.input := by
  unfold RLWEScalarInput.toRecoveryScalarInput input toRecoveryOriginalScalar
    RecoveryOriginalScalar.input RecoveryScalarInput.ofSamples
  dsimp only
  rw [writtenFieldDegree_eq I.root I.gs]

def Correct (output : List ℤ) : Prop :=
  I.toRecoveryOriginalScalar.Correct output

def Isolated : Prop :=
  ∃ t : 𝓞 I.F, primeReduce I.F I.q I.a₁ * primeReduce I.F I.q t = 1 ∧
    ∀ t' : 𝓞 I.F, primeReduce I.F I.q I.a₁ * primeReduce I.F I.q t' = 1 →
      let W := (I.toRecoveryOriginalScalar.augmented t').degree.term 1
      I.toRecoveryOriginalScalar.point ∈ W.val ∧
        ∀ y ∈ W.val, y 1 = 1 → y = I.toRecoveryOriginalScalar.point

theorem prepare_eq_toRecoveryOriginalScalar :
    I.input.toRecoveryScalarInput.prepare = I.toRecoveryOriginalScalar.input.prepare := by
  unfold RecoveryScalarInput.prepare RecoveryScalarInput.prepareAt
  dsimp only [RLWEScalarInput.toRecoveryScalarInput, input, toRecoveryOriginalScalar,
    RecoveryOriginalScalar.input, RecoveryScalarInput.ofSamples]
  rw [writtenFieldDegree_eq I.root I.gs]

theorem isolated_prepare_isSome (iso : I.Isolated) :
    I.input.toRecoveryScalarInput.prepare.isSome = true := by
  rw [I.prepare_eq_toRecoveryOriginalScalar]
  have hq : I.q ≠ 0 := by have := I.modulus; omega
  have iff := (RecoveryScalarInput.ofSamples_queries I.root I.large I.gs hq
    I.a₁ I.a₂ I.u₁ I.u₂
    I.toRecoveryOriginalScalar.wx I.toRecoveryOriginalScalar.wh I.toRecoveryOriginalScalar.wy
    I.toRecoveryOriginalScalar.hx I.toRecoveryOriginalScalar.hh I.toRecoveryOriginalScalar.hy).1
  obtain ⟨t, ht, _⟩ := iso
  exact iff.mpr (isUnit_iff_exists_inv.mpr ⟨primeReduce I.F I.q t, ht⟩)

set_option maxHeartbeats 2400000 in
private theorem exactOutputAt (iso : I.Isolated) (n : ℕ)
    (dim : n = (I.root.powerBasis ℚ).dim)
    (p : (Fin n → ℚ) × SmoothTotientInput × SmoothTotientInput)
    (prep : I.toRecoveryOriginalScalar.input.prepareAt n = some p)
    (augmentedRows : Rows)
    (augmentedExact : ∀ w : SmoothTotientWitness, w.input = p.2.2 →
      IsFiltrationInBasis w.lattice w.basis augmentedRows) :
    ∃ z, recoveryFinishScalarAt I.m n I.q I.input.generators p.1
      (RecoveryScalarInput.coefficients n I.input.u₁) p.2.2 augmentedRows = some z ∧
      I.Correct z := by
  subst n
  let R := I.toRecoveryOriginalScalar
  let b := I.root.powerBasis ℚ
  have hq : I.q ≠ 0 := by have := I.modulus; omega
  have spec := (recoveryPrepareScalar_valid I.root I.large I.gs hq I.a₁ I.a₂ I.u₁ I.u₂
    R.wx R.wh R.wy R.hx R.hh R.hy).2
  rw [show R.input.prepareAt b.dim = _ from
    RecoveryScalarInput.ofSamples_prepareAt I.root I.gs I.q I.a₁ I.a₂ I.u₁ I.u₂
      R.wx R.wh R.wy] at prep
  obtain ⟨t, invWritten, inv, queries, _⟩ := spec p.1 p.2.1 p.2.2 prep
  have exactQueries := recoveryScalarQueries_correct I.root I.gs hq (I.a₂ * t)
    (I.u₂ - (I.a₂ * t) * I.u₁) R.wx R.wh R.wy R.hx R.hh R.hy
  obtain ⟨β, γ, encoding⟩ := exactQueries
  let Y := R.augmented t
  let H := diagonal fun j => (R.augmentedWeight j : I.F)
  have qeq : (p.2.1, p.2.2) =
      (smoothTotientInput I.root I.gs (R.homogeneous t) β
        (diagonal fun j => (R.publicWeight j : I.F)),
      smoothTotientInput I.root I.gs Y γ H) := queries.symm.trans encoding
  have yy : Y.Full := recoveryGraphLattice_full _ _ _ hq
  have gramY (v : Place I.F ℂ) : Y.metric.gram v = H.map v :=
    recoveryWeightMetric_gram R.augmentedWeight R.augmentedWeight_pos v
  let wy : SmoothTotientWitness :=
    ⟨I.m, I.large, I.K, I.ζ, I.root, I.gs, 3, by decide, _, Y, γ, H, Y.rk_fin, gramY⟩
  have vY := augmentedExact wy (congrArg Prod.snd qeq).symm
  have uWritten : RecoveryScalarInput.coefficients b.dim I.input.u₁ =
      b.basis.equivFun (((I.u₁ : I.F) : I.K)) := by
    funext j
    change (List.ofFn fun i => b.basis.repr (((I.u₁ : I.F) : I.K)) i).getD j.val 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt), List.getElem_ofFn]
    rfl
  obtain ⟨_, _, isolate⟩ := iso
  obtain ⟨mem, alone⟩ := isolate t inv
  obtain ⟨B, cols, z, output, decoded⟩ := recoveryFinishScalarAt_encoded I.root I.gs Y γ H
    I.a₁ I.u₁ I.e₁ t I.secret inv I.first vY
    (isTerm_iff_library.mpr (Y.degree.isTerm_term 1)) mem (by rfl) (by rfl) alone
  refine ⟨List.ofFn z, ?_, B, cols, z, rfl, decoded⟩
  rw [invWritten, uWritten, congrArg Prod.snd qeq]
  exact output

theorem exactOutput (iso : I.Isolated)
    (h : I.input.toRecoveryScalarInput.prepare.isSome = true)
    (augmentedRows : Rows)
    (augmentedExact : ∀ w : SmoothTotientWitness,
      w.input = (I.input.toRecoveryScalarInput.prepare.get h).2.2 →
      IsFiltrationInBasis w.lattice w.basis augmentedRows) :
    ∃ z, recoveryFinishScalar I.m I.q I.input.generators
      (I.input.toRecoveryScalarInput.prepare.get h).1
      (RecoveryScalarInput.coefficients I.m.totient I.input.u₁)
      (I.input.toRecoveryScalarInput.prepare.get h).2.2 augmentedRows = some z ∧
      I.Correct z := by
  have eq : I.toRecoveryOriginalScalar.input.prepareAt I.m.totient =
      some (I.input.toRecoveryScalarInput.prepare.get h) := by
    change I.toRecoveryOriginalScalar.input.prepare = _
    rw [← I.prepare_eq_toRecoveryOriginalScalar]
    exact (Option.some_get h).symm
  exact I.exactOutputAt iso I.m.totient
    ((IsCyclotomicExtension.Rat.finrank I.m I.K).symm.trans (I.root.powerBasis ℚ).finrank)
    _ eq augmentedRows augmentedExact

end RLWEOriginalScalar

private theorem oneFiltrationNonempty : Nonempty SmoothTotientInstance := by
  let : NeZero (2 : ℕ) := ⟨by decide⟩
  obtain ⟨w, _, _, _, _, _, _, _⟩ := recoveryScalarQueries_haveWitnesses
    (IsCyclotomicExtension.zeta_spec 2 ℚ (CyclotomicField 2 ℚ)) (by decide) []
    (q := 2) (by decide) 0 0 1 1 1 (by decide) (by decide) (by decide)
  exact ⟨⟨w.input, ⟨w, rfl⟩⟩⟩

private theorem RLWEOriginalScalar.queryInstance (I : RLWEOriginalScalar)
    (h : I.input.toRecoveryScalarInput.prepare.isSome = true) :
    let p := I.input.toRecoveryScalarInput.prepare.get h
    ∃ w : SmoothTotientInstance,
      w.input = p.2.2 ∧ w.witness.m = I.m ∧ w.witness.rank ≤ 3 := by
  intro p
  have h' : I.toRecoveryOriginalScalar.input.prepare.isSome = true := by
    rwa [← I.prepare_eq_toRecoveryOriginalScalar]
  obtain ⟨_, v, _, ev, _, mv, _, rv⟩ :=
    (RecoveryScalarInput.ofSamples_queries I.root I.large I.gs
      (show I.q ≠ 0 by have := I.modulus; omega) I.a₁ I.a₂ I.u₁ I.u₂
      I.toRecoveryOriginalScalar.wx I.toRecoveryOriginalScalar.wh I.toRecoveryOriginalScalar.wy
      I.toRecoveryOriginalScalar.hx I.toRecoveryOriginalScalar.hh I.toRecoveryOriginalScalar.hy).2 h'
  have peq : (I.toRecoveryOriginalScalar.input.prepare.get h').2.2 = p.2.2 := by
    exact congrArg (fun q => q.2.2) (Option.some.inj
      ((Option.some_get h').trans
        (I.prepare_eq_toRecoveryOriginalScalar.symm.trans (Option.some_get h).symm)))
  let inst : SmoothTotientInstance := ⟨v.input, ⟨v, rfl⟩⟩
  have eqM : inst.witness.m = v.m := congrArg Prod.fst inst.witness_input
  have eqR : inst.witness.rank = v.rank :=
    congrArg (fun q : SmoothTotientInput => q.2.2.1) inst.witness_input
  exact ⟨inst, ev.trans peq, eqM.trans mv, eqR.le.trans rv.le⟩

private theorem rlweRawQueryInstance (I : RLWEOriginalScalar)
    (x : RLWEScalarInput) [NeZero x.conductor] (eq : I.input = x)
    (h : x.toRecoveryScalarInput.prepare.isSome = true) :
    let p := x.toRecoveryScalarInput.prepare.get h
    ∃ w : SmoothTotientInstance,
      w.input = p.2.2 ∧ w.witness.m = x.conductor ∧ w.witness.rank ≤ 3 := by
  subst x
  exact I.queryInstance h

set_option maxHeartbeats 2400000 in
/-- Theorem 1 (one-filtration scalar Ring-LWE recovery, ambient `TotientSmooth`):
one uniform quantum program achieves worst-case time and qubit bounds on every
`RLWEOriginalScalar` input, and on every isolated instance recovers the secret
with zero error and probability at least `1 / 2` using a single filtration call. -/
theorem rlweOneFiltration_instance_recovery :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (I : RLWEOriginalScalar) (b : ℕ), 2 ≤ b → TotientSmooth I.m b →
      let κ := (wordsOf I.input).length
      let bound := Real.exp (C * periodSmoothSize I.m b ^ 2) * (1 + (bitSize I.input : ℝ)) ^ E
      QubitsOn P [κ] (wordsOf I.input) bound ∧
      ∃ T W : ℕ, (T : ℝ) ≤ bound ∧ W ≤ T ∧ HaltsOn P [κ] (wordsOf I.input) T ∧
        (I.Isolated →
          (∀ r ∈ runs P [κ] T (wordsOf I.input) W, r.weight ≠ 0 →
            r.out = 0 ∨ ∃ z, I.Correct z ∧ Says r.out z) ∧
          (1 / 2 : ℝ) ≤ outputWeight P [κ] T (wordsOf I.input)
            (fun out : BitVec W => ∃ z, I.Correct z ∧ Says out z)) := by
  classical
  let : Nonempty SmoothTotientInstance := oneFiltrationNonempty
  obtain ⟨filtration, a, cutoff, solves⟩ := smoothTotientInstanceProgram
  obtain ⟨t, runner⟩ := exists_runner filtration
  let Raw := {x : RLWEScalarInput // ∃ I : RLWEOriginalScalar, I.input = x}
  let original (j : Raw) := j.2.choose
  have agrees (j : Raw) : (original j).input = j.val := j.2.choose_spec
  let raw (j : Raw) : RLWEScalarInput := j.val
  have large (j : Raw) : 2 ≤ (raw j).conductor :=
    (congrArg RLWEScalarInput.conductor (agrees j)) ▸ (original j).large
  let : ∀ j : Raw, NeZero (raw j).conductor := fun j => ⟨by have := large j; omega⟩
  have width (j : Raw) : (raw j).a₁.length = (raw j).conductor.totient := by
    change j.val.a₁.length = j.val.conductor.totient
    rw [← agrees j]
    exact (original j).input_width
  let w (j : Raw) (h : (raw j).toRecoveryScalarInput.prepare.isSome = true) :=
    (rlweRawQueryInstance (original j) (raw j) (agrees j) h).choose
  have props (j : Raw) (h : (raw j).toRecoveryScalarInput.prepare.isSome = true) :=
    (rlweRawQueryInstance (original j) (raw j) (agrees j) h).choose_spec
  obtain ⟨s, c, tier, compiled⟩ := rlweOneFiltrationRun_runs raw large width
    runner a cutoff w props
  refine ⟨s.prog, c.2, 16 * (c.1 : ℝ) + 64 * c.2 + 1, by positivity, ?_⟩
  intro I b hb smooth κ bound
  let j : Raw := ⟨I.input, ⟨I, rfl⟩⟩
  have proof := compiled j κ
  have valid := gives_wordsOf I.input
  obtain ⟨qubits, halts⟩ := proof.halts _ valid.1 valid.begins
  obtain ⟨W, hW, answers, law⟩ := proof.out _ valid.1 valid.begins
  have budgetLe :
      (budgetTime c I.input.conductor (totientPrimeCap I.input.conductor) κ : ℝ) ≤ bound :=
    rlweScalarBudget_bitSize I.input c hb smooth
  refine ⟨qubits.mono budgetLe, _, W, budgetLe, hW, halts, ?_⟩
  intro iso
  have hprep : I.input.toRecoveryScalarInput.prepare.isSome = true :=
    I.isolated_prepare_isSome iso
  have ht : NoError (rlweOneFiltrationRun t a cutoff I.input (w j)) I.Correct :=
    rlweOneFiltrationRun_noError I.input runner a cutoff solves (w j) hprep
      (props j hprep).1 I.Correct
      (fun augRows hv => I.exactOutput iso hprep augRows
        (fun w' e => hv w' (e.trans (props j hprep).1.symm)))
  refine ⟨fun r mem occurs =>
      (answers r mem occurs).imp_right fun ⟨z, ran, said⟩ => ⟨z, ht.sure _ ran z rfl, said⟩, ?_⟩
  refine half_le_of_one_sub_le ((Alg.prob_mono ?_).trans ht.fail) (law I.Correct)
  rintro (_ | z) o bad
  · rfl
  · exact (bad ⟨z, rfl, ht.sure _ o z rfl⟩).elim

set_option maxHeartbeats 2400000 in
/-- Theorem 1 (one-filtration scalar Ring-LWE recovery, intrinsic `DegreeSmooth`):
one uniform quantum program achieves worst-case time and qubit bounds on every
`RLWEOriginalScalar` input, and on every isolated instance recovers the secret
with zero error and probability at least `1 / 2` using a single filtration call. -/
theorem rlweOneFiltration_instance_recovery_degree :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (I : RLWEOriginalScalar) (b : ℕ), 2 ≤ b → DegreeSmooth (finrank ℚ I.F) b →
      let κ := (wordsOf I.input).length
      let bound := Real.exp (C * periodSmoothSize I.m b ^ 2) * (1 + (bitSize I.input : ℝ)) ^ E
      QubitsOn P [κ] (wordsOf I.input) bound ∧
      ∃ T W : ℕ, (T : ℝ) ≤ bound ∧ W ≤ T ∧ HaltsOn P [κ] (wordsOf I.input) T ∧
        (I.Isolated →
          (∀ r ∈ runs P [κ] T (wordsOf I.input) W, r.weight ≠ 0 →
            r.out = 0 ∨ ∃ z, I.Correct z ∧ Says r.out z) ∧
          (1 / 2 : ℝ) ≤ outputWeight P [κ] T (wordsOf I.input)
            (fun out : BitVec W => ∃ z, I.Correct z ∧ Says out z)) := by
  classical
  let : Nonempty SmoothTotientInstance := oneFiltrationNonempty
  obtain ⟨filtration, a, cutoff, solves⟩ := smoothTotientInstanceProgram
  obtain ⟨t, runner⟩ := exists_runner filtration
  let Raw := {x : RLWEScalarInput // ∃ I : RLWEOriginalScalar, I.input = x}
  let original (j : Raw) := j.2.choose
  have agrees (j : Raw) : (original j).input = j.val := j.2.choose_spec
  let raw (j : Raw) : RLWEScalarInput := j.val
  have large (j : Raw) : 2 ≤ (raw j).conductor :=
    (congrArg RLWEScalarInput.conductor (agrees j)) ▸ (original j).large
  let : ∀ j : Raw, NeZero (raw j).conductor := fun j => ⟨by have := large j; omega⟩
  have width (j : Raw) : (raw j).a₁.length = (raw j).conductor.totient := by
    change j.val.a₁.length = j.val.conductor.totient
    rw [← agrees j]
    exact (original j).input_width
  let w (j : Raw) (h : (raw j).toRecoveryScalarInput.prepare.isSome = true) :=
    (rlweRawQueryInstance (original j) (raw j) (agrees j) h).choose
  have props (j : Raw) (h : (raw j).toRecoveryScalarInput.prepare.isSome = true) :=
    (rlweRawQueryInstance (original j) (raw j) (agrees j) h).choose_spec
  have degrees (j : Raw) (h : (raw j).toRecoveryScalarInput.prepare.isSome = true) :
      finrank ℚ (cyclotomicFixedField (w j h).witness.K (w j h).witness.generators) =
        writtenFieldDegree (raw j).conductor (raw j).generators := by
    have gens := RecoveryScalarInput.prepare_generators (raw j).toRecoveryScalarInput h
    exact recoveryWitness_degree_eq (w j h).witness _ (props j h).2.1 _
      ((congrArg (fun z : SmoothTotientInput => z.2.1)
        ((w j h).witness_input.trans (props j h).1)).trans gens.2)
  obtain ⟨s, c, tier, compiled⟩ := rlweOneFiltrationRun_runs_degree raw large width
    runner a cutoff w props degrees
  refine ⟨s.prog, c.2, 16 * (c.1 : ℝ) + 64 * c.2 + 1, by positivity, ?_⟩
  intro I b hb smooth κ bound
  let j : Raw := ⟨I.input, ⟨I, rfl⟩⟩
  have proof := compiled j κ
  have valid := gives_wordsOf I.input
  obtain ⟨qubits, halts⟩ := proof.halts _ valid.1 valid.begins
  obtain ⟨W, hW, answers, law⟩ := proof.out _ valid.1 valid.begins
  have budgetLe :
      (budgetTime c I.input.conductor (writtenFieldPrimeCap I.input.conductor I.input.generators) κ : ℝ) ≤
        bound :=
    rlweScalarDegreeBudget_bitSize I.input c (b := b) hb (by rwa [I.input_degree])
  refine ⟨qubits.mono budgetLe, _, W, budgetLe, hW, halts, ?_⟩
  intro iso
  have hprep : I.input.toRecoveryScalarInput.prepare.isSome = true :=
    I.isolated_prepare_isSome iso
  have ht : NoError (rlweOneFiltrationRun t a cutoff I.input (w j)) I.Correct :=
    rlweOneFiltrationRun_noError I.input runner a cutoff solves (w j) hprep
      (props j hprep).1 I.Correct
      (fun augRows hv => I.exactOutput iso hprep augRows
        (fun w' e => hv w' (e.trans (props j hprep).1.symm)))
  refine ⟨fun r mem occurs =>
      (answers r mem occurs).imp_right fun ⟨z, ran, said⟩ => ⟨z, ht.sure _ ran z rfl, said⟩, ?_⟩
  refine half_le_of_one_sub_le ((Alg.prob_mono ?_).trans ht.fail) (law I.Correct)
  rintro (_ | z) o bad
  · rfl
  · exact (bad ⟨z, rfl, ht.sure _ o z rfl⟩).elim

/-! ## Certified two-trial scalar recovery directly on `RLWEScalarInput` -/

/-- Two-trial certified recovery directly on `RLWEScalarInput`, computing the
squared weights `(1, 2 n² M² H², 1)` inside the program before invoking
`recoveryScalarRetryRun`. -/
noncomputable def rlweCertifiedTwoTrialsRun
    (t : ∀ q, Alg runSig (clockSig.Answer q)) (a : ℕ) (cutoff : ℕ × ℕ)
    (x : RLWEScalarInput) [NeZero x.conductor]
    (w : x.toRecoveryScalarInput.prepare.isSome = true →
      SmoothTotientInstance × SmoothTotientInstance) :
    Alg runSig (Option (List ℤ)) :=
  recoveryScalarRetryRun t a cutoff x.toRecoveryScalarInput w

theorem rlweCertifiedTwoTrialsRun_runs {ι : Type} (x : ι → RLWEScalarInput)
    [∀ i, NeZero (x i).conductor]
    (large : ∀ i, 2 ≤ (x i).conductor)
    (width : ∀ i, (x i).a₁.length = (x i).conductor.totient)
    {P : Prog Empty Empty} {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    (a : ℕ) (cutoff : ℕ × ℕ)
    (w : ∀ i, (x i).toRecoveryScalarInput.prepare.isSome = true →
      SmoothTotientInstance × SmoothTotientInstance)
    (wx : ∀ i h, let p := (w i h).1
      p.input = ((x i).toRecoveryScalarInput.prepare.get h).2.1 ∧
      p.witness.m = (x i).conductor ∧ p.witness.rank ≤ 3)
    (wy : ∀ i h, let p := (w i h).2
      p.input = ((x i).toRecoveryScalarInput.prepare.get h).2.2 ∧
      p.witness.m = (x i).conductor ∧ p.witness.rank ≤ 3) :
    ∃ (s : Long.Source) (c : ℕ × ℕ) (tier : ℕ → BinaryTree → ℕ), ∀ i κ,
      Long.Runs s κ (enc (x i)) (rlweCertifiedTwoTrialsRun t a cutoff (x i) (w i))
        (budgetTime c (x i).conductor (totientPrimeCap (x i).conductor) κ)
        {tier κ (enc (x i))} := by
  let m i := (x i).conductor
  let b i := totientPrimeCap (m i)
  let raw i := enc (x i)
  let Γ := budgeted m b raw
  let R i := (x i).toRecoveryScalarInput.prepare.isSome = true
  let Δ := Γ.sub R
  have input : Poly Γ x := ⟨.inp, PBd.two_of_two⟩
  have input₀ : Poly (.given raw) x := Poly.given
  have hm₀ := RLWEScalarInput.conductor_poly input₀ width
  have hb₀ := totientPrimeCap_poly hm₀ large
  have hm := RLWEScalarInput.conductor_poly input width
  have hrec := RLWEScalarInput.toRecoveryScalarInput_poly input hm
  have prep := RecoveryScalarInput.prepare_poly hrec hm
  have got : Poly Δ fun j => ((x j.1).toRecoveryScalarInput.prepare.get j.2) :=
    prep.weakenSub.option_get
  have hx : Poly Δ fun j => ((w j.1 j.2).1).input :=
    got.snd.fst.congr fun j => (wx j.1 j.2).1.symm
  have hy : Poly Δ fun j => ((w j.1 j.2).2).input :=
    got.snd.snd.congr fun j => (wy j.1 j.2).1.symm
  obtain ⟨D, room⟩ := recoveryClockRoom_bound a 3
  have allowance : PBd Γ fun i => budget (m i) (b i) ^ D := pbd_budgeted.pow D
  have rooms (u : Δ.ι → SmoothTotientInstance)
      (spec : ∀ j, (u j).witness.m = m j.1 ∧ (u j).witness.rank ≤ 3) :
      PBd Δ fun j => budget (2 ^ ((u j).workRoom a).size) 1 := by
    refine allowance.weakenSub.of_le fun j => ?_
    have equality :
        (⟨(u j).witness.input, ⟨(u j).witness, rfl⟩⟩ : SmoothTotientInstance) = u j := by
      apply oneFiltrationInstance_input_injective
      exact (u j).witness_input
    have sm : TotientSmooth (u j).witness.m (b j.1) :=
      (spec j).1 ▸ totientPrimeCap_smooth (m := m j.1)
    simpa only [equality, (spec j).1] using room (u j).witness (b j.1) (spec j).2
      (totientPrimeCap_two_le _) sm
  let hraw := hrec.weakenSub (R := R)
  let hm' := hm.weakenSub (R := R)
  let u := RecoveryScalarInput.coefficients_poly (Poly.un_totient hm')
    hraw.snd.snd.snd.snd.snd.fst
  let finish (j : Δ.ι) (p q : Option Rows) := p.bind fun pub => q.bind fun aug =>
    let I := (x j.1).toRecoveryScalarInput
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
  have success : Long.Prompt Δ
      (fun j => rlweCertifiedTwoTrialsRun t a cutoff (x j.1) (w j.1)) := by
    refine paired.congr fun j => ?_
    rw [rlweCertifiedTwoTrialsRun, recoveryScalarRetryRun, dite_eq_left j.2,
      (wx j.1 j.2).1, (wy j.1 j.2).1]
  have failure : Long.Prompt (Γ.sub fun i => ¬ R i)
      (fun j => rlweCertifiedTwoTrialsRun t a cutoff (x j.1) (w j.1)) :=
    (Timed.pure (QL.Poly.const (none : Option (List ℤ)))).congr fun j => by
      rw [rlweCertifiedTwoTrialsRun, recoveryScalarRetryRun, dite_eq_right j.2]
  have prompt : Long.Prompt Γ (fun i => rlweCertifiedTwoTrialsRun t a cutoff (x i) (w i)) :=
    (Timed.ite prep.option_isSome.eq_true success failure).congr fun i => by split <;> rfl
  have exponent := hm₀.toPoly.budgetExp hb₀.toPoly
  obtain ⟨s, c, tier, run⟩ := prompt.performs_self 1
    (fun i => (totientPrimeCap_two_le (m i)).trans' (by decide))
    exponent (fun _ => le_rfl) (fun i => by rw [pow_one]; rfl) exponent.indifferent
  exact ⟨s, c, tier, run⟩

theorem rlweCertifiedTwoTrialsRun_runs_degree {ι : Type} (x : ι → RLWEScalarInput)
    [∀ i, NeZero (x i).conductor]
    (_large : ∀ i, 2 ≤ (x i).conductor)
    (width : ∀ i, (x i).a₁.length = (x i).conductor.totient)
    {P : Prog Empty Empty} {t : ∀ q, Alg runSig (clockSig.Answer q)} (runner : Runner P t)
    (a : ℕ) (cutoff : ℕ × ℕ)
    (w : ∀ i, (x i).toRecoveryScalarInput.prepare.isSome = true →
      SmoothTotientInstance × SmoothTotientInstance)
    (wx : ∀ i h, let p := (w i h).1
      p.input = ((x i).toRecoveryScalarInput.prepare.get h).2.1 ∧
      p.witness.m = (x i).conductor ∧ p.witness.rank ≤ 3)
    (wy : ∀ i h, let p := (w i h).2
      p.input = ((x i).toRecoveryScalarInput.prepare.get h).2.2 ∧
      p.witness.m = (x i).conductor ∧ p.witness.rank ≤ 3)
    (degrees : ∀ i h,
      finrank ℚ (cyclotomicFixedField (w i h).1.witness.K (w i h).1.witness.generators) =
        writtenFieldDegree (x i).conductor (x i).generators ∧
      finrank ℚ (cyclotomicFixedField (w i h).2.witness.K (w i h).2.witness.generators) =
        writtenFieldDegree (x i).conductor (x i).generators) :
    ∃ (s : Long.Source) (c : ℕ × ℕ) (tier : ℕ → BinaryTree → ℕ), ∀ i κ,
      Long.Runs s κ (enc (x i)) (rlweCertifiedTwoTrialsRun t a cutoff (x i) (w i))
        (budgetTime c (x i).conductor (writtenFieldPrimeCap (x i).conductor (x i).generators) κ)
        {tier κ (enc (x i))} := by
  let m i := (x i).conductor
  let b i := writtenFieldPrimeCap (m i) (x i).generators
  let raw i := enc (x i)
  let Γ := budgeted m b raw
  let R i := (x i).toRecoveryScalarInput.prepare.isSome = true
  let Δ := Γ.sub R
  have input : Poly Γ x := ⟨.inp, PBd.two_of_two⟩
  have input₀ : Poly (.given raw) x := Poly.given
  have hm₀ := RLWEScalarInput.conductor_poly input₀ width
  have hb₀ := writtenFieldPrimeCap_poly hm₀ input₀.snd.snd.fst
  have hm := RLWEScalarInput.conductor_poly input width
  have hrec := RLWEScalarInput.toRecoveryScalarInput_poly input hm
  have prep := RecoveryScalarInput.prepare_poly hrec hm
  have got : Poly Δ fun j => ((x j.1).toRecoveryScalarInput.prepare.get j.2) :=
    prep.weakenSub.option_get
  have hx : Poly Δ fun j => ((w j.1 j.2).1).input :=
    got.snd.fst.congr fun j => (wx j.1 j.2).1.symm
  have hy : Poly Δ fun j => ((w j.1 j.2).2).input :=
    got.snd.snd.congr fun j => (wy j.1 j.2).1.symm
  obtain ⟨D, room⟩ := recoveryDegreeClockRoom_bound a 3
  have allowance : PBd Γ fun i => budget (m i) (b i) ^ D := pbd_budgeted.pow D
  have rooms (u : Δ.ι → SmoothTotientInstance)
      (spec : ∀ j, (u j).witness.m = m j.1 ∧ (u j).witness.rank ≤ 3 ∧
        finrank ℚ (cyclotomicFixedField (u j).witness.K (u j).witness.generators) =
          writtenFieldDegree (m j.1) (x j.1).generators) :
      PBd Δ fun j => budget (2 ^ ((u j).workRoom a).size) 1 := by
    refine allowance.weakenSub.of_le fun j => ?_
    have equality :
        (⟨(u j).witness.input, ⟨(u j).witness, rfl⟩⟩ : SmoothTotientInstance) = u j := by
      apply oneFiltrationInstance_input_injective
      exact (u j).witness_input
    have sm : DegreeSmooth
        (finrank ℚ (cyclotomicFixedField (u j).witness.K (u j).witness.generators)) (b j.1) := by
      have pos : 0 < writtenFieldDegree (m j.1) (x j.1).generators :=
        (spec j).2.2 ▸ finrank_pos
      rw [(spec j).2.2]
      exact degreePrimeCap_smooth pos
    simpa only [equality, (spec j).1] using room (u j).witness (b j.1) (spec j).2.1
      (degreePrimeCap_two_le _) sm
  let hraw := hrec.weakenSub (R := R)
  let hm' := hm.weakenSub (R := R)
  let u := RecoveryScalarInput.coefficients_poly (Poly.un_totient hm')
    hraw.snd.snd.snd.snd.snd.fst
  let finish (j : Δ.ι) (p q : Option Rows) := p.bind fun pub => q.bind fun aug =>
    let I := (x j.1).toRecoveryScalarInput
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
    (rooms (fun j => (w j.1 j.2).1) fun j => ⟨(wx j.1 j.2).2.1, (wx j.1 j.2).2.2, (degrees j.1 j.2).1⟩)
    (rooms (fun j => (w j.1 j.2).2) fun j => ⟨(wy j.1 j.2).2.1, (wy j.1 j.2).2.2, (degrees j.1 j.2).2⟩) post
  have success : Long.Prompt Δ
      (fun j => rlweCertifiedTwoTrialsRun t a cutoff (x j.1) (w j.1)) := by
    refine paired.congr fun j => ?_
    rw [rlweCertifiedTwoTrialsRun, recoveryScalarRetryRun, dite_eq_left j.2,
      (wx j.1 j.2).1, (wy j.1 j.2).1]
  have failure : Long.Prompt (Γ.sub fun i => ¬ R i)
      (fun j => rlweCertifiedTwoTrialsRun t a cutoff (x j.1) (w j.1)) :=
    (Timed.pure (QL.Poly.const (none : Option (List ℤ)))).congr fun j => by
      rw [rlweCertifiedTwoTrialsRun, recoveryScalarRetryRun, dite_eq_right j.2]
  have prompt : Long.Prompt Γ (fun i => rlweCertifiedTwoTrialsRun t a cutoff (x i) (w i)) :=
    (Timed.ite prep.option_isSome.eq_true success failure).congr fun i => by split <;> rfl
  have exponent := hm₀.toPoly.budgetExp hb₀.toPoly
  obtain ⟨s, c, tier, run⟩ := prompt.performs_self 1
    (fun i => (degreePrimeCap_two_le (writtenFieldDegree (m i) (x i).generators)).trans' (by decide))
    exponent (fun _ => le_rfl) (fun i => by rw [pow_one]; rfl) exponent.indifferent
  exact ⟨s, c, tier, run⟩

private theorem RLWEOriginalScalar.queryPairInstances (I : RLWEOriginalScalar)
    (h : I.input.toRecoveryScalarInput.prepare.isSome = true) :
    let p := I.input.toRecoveryScalarInput.prepare.get h
    ∃ w : SmoothTotientInstance × SmoothTotientInstance,
      (w.1.input = p.2.1 ∧ w.1.witness.m = I.m ∧ w.1.witness.rank ≤ 3) ∧
      (w.2.input = p.2.2 ∧ w.2.witness.m = I.m ∧ w.2.witness.rank ≤ 3) := by
  intro p
  have h' : I.toRecoveryOriginalScalar.input.prepare.isSome = true := by
    rwa [← I.prepare_eq_toRecoveryOriginalScalar]
  obtain ⟨u, v, eu, ev, mu, mv, ru, rv⟩ :=
    (RecoveryScalarInput.ofSamples_queries I.root I.large I.gs
      (show I.q ≠ 0 by have := I.modulus; omega) I.a₁ I.a₂ I.u₁ I.u₂
      I.toRecoveryOriginalScalar.wx I.toRecoveryOriginalScalar.wh I.toRecoveryOriginalScalar.wy
      I.toRecoveryOriginalScalar.hx I.toRecoveryOriginalScalar.hh I.toRecoveryOriginalScalar.hy).2 h'
  have peq : I.toRecoveryOriginalScalar.input.prepare.get h' = p :=
    Option.some.inj ((Option.some_get h').trans
      (I.prepare_eq_toRecoveryOriginalScalar.symm.trans (Option.some_get h).symm))
  let inst (z : SmoothTotientWitness) : SmoothTotientInstance := ⟨z.input, ⟨z, rfl⟩⟩
  have eqM (z : SmoothTotientWitness) : (inst z).witness.m = z.m :=
    congrArg Prod.fst (inst z).witness_input
  have eqR (z : SmoothTotientWitness) : (inst z).witness.rank = z.rank :=
    congrArg (fun q : SmoothTotientInput => q.2.2.1) (inst z).witness_input
  exact ⟨(inst u, inst v),
    ⟨eu.trans (congrArg (fun q => q.2.1) peq), (eqM u).trans mu, (eqR u).le.trans (ru.le.trans (by decide))⟩,
    ⟨ev.trans (congrArg (fun q => q.2.2) peq), (eqM v).trans mv, (eqR v).le.trans rv.le⟩⟩

private theorem rlweRawQueryPairInstances (I : RLWEOriginalScalar)
    (x : RLWEScalarInput) [NeZero x.conductor] (eq : I.input = x)
    (h : x.toRecoveryScalarInput.prepare.isSome = true) :
    let p := x.toRecoveryScalarInput.prepare.get h
    ∃ w : SmoothTotientInstance × SmoothTotientInstance,
      (w.1.input = p.2.1 ∧ w.1.witness.m = x.conductor ∧ w.1.witness.rank ≤ 3) ∧
      (w.2.input = p.2.2 ∧ w.2.witness.m = x.conductor ∧ w.2.witness.rank ≤ 3) := by
  subst x
  exact I.queryPairInstances h

set_option maxHeartbeats 2400000 in
/-- Certified two-trial scalar Ring-LWE recovery directly on `RLWEScalarInput`
(ambient `TotientSmooth`). -/
theorem rlweCertifiedTwoTrials_instance_recovery :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (I : RLWEOriginalScalar), I.toRecoveryOriginalScalar.RecoveryPromise →
      ∀ b : ℕ, 2 ≤ b → TotientSmooth I.m b →
      let κ := (wordsOf I.input).length
      let bound := Real.exp (C * periodSmoothSize I.m b ^ 2) * (1 + (bitSize I.input : ℝ)) ^ E
      QubitsOn P [κ] (wordsOf I.input) bound ∧
      ∃ T W : ℕ, (T : ℝ) ≤ bound ∧ W ≤ T ∧ HaltsOn P [κ] (wordsOf I.input) T ∧
        (∀ r ∈ runs P [κ] T (wordsOf I.input) W, r.weight ≠ 0 →
          r.out = 0 ∨ ∃ z, I.Correct z ∧ Says r.out z) ∧
        (I.toRecoveryOriginalScalar.Certifiable →
          (9 / 16 : ℝ) ≤ outputWeight P [κ] T (wordsOf I.input)
            (fun out : BitVec W => ∃ z, I.Correct z ∧ Says out z)) := by
  classical
  let : Nonempty SmoothTotientInstance := oneFiltrationNonempty
  obtain ⟨filtration, a, cutoff, solves⟩ := smoothTotientInstanceProgram
  obtain ⟨t, runner⟩ := exists_runner filtration
  let Raw := {x : RLWEScalarInput // ∃ I : RLWEOriginalScalar, I.input = x}
  let original (j : Raw) := j.2.choose
  have agrees (j : Raw) : (original j).input = j.val := j.2.choose_spec
  let raw (j : Raw) : RLWEScalarInput := j.val
  have large (j : Raw) : 2 ≤ (raw j).conductor :=
    (congrArg RLWEScalarInput.conductor (agrees j)) ▸ (original j).large
  let : ∀ j : Raw, NeZero (raw j).conductor := fun j => ⟨by have := large j; omega⟩
  have width (j : Raw) : (raw j).a₁.length = (raw j).conductor.totient := by
    change j.val.a₁.length = j.val.conductor.totient
    rw [← agrees j]
    exact (original j).input_width
  let w (j : Raw) (h : (raw j).toRecoveryScalarInput.prepare.isSome = true) :=
    (rlweRawQueryPairInstances (original j) (raw j) (agrees j) h).choose
  have props (j : Raw) (h : (raw j).toRecoveryScalarInput.prepare.isSome = true) :=
    (rlweRawQueryPairInstances (original j) (raw j) (agrees j) h).choose_spec
  obtain ⟨s, c, tier, compiled⟩ := rlweCertifiedTwoTrialsRun_runs raw large width
    runner a cutoff w (fun j h => (props j h).1) (fun j h => (props j h).2)
  refine ⟨s.prog, c.2, 16 * (c.1 : ℝ) + 64 * c.2 + 1, by positivity, ?_⟩
  intro I promise b hb smooth κ bound
  let j : Raw := ⟨I.input, ⟨I, rfl⟩⟩
  have proof := compiled j κ
  have valid := gives_wordsOf I.input
  obtain ⟨qubits, halts⟩ := proof.halts _ valid.1 valid.begins
  obtain ⟨W, hW, answers, law⟩ := proof.out _ valid.1 valid.begins
  have budgetLe :
      (budgetTime c I.input.conductor (totientPrimeCap I.input.conductor) κ : ℝ) ≤ bound :=
    rlweScalarBudget_bitSize I.input c hb smooth
  have sure := recoveryScalarRetryRun_sure I.input.toRecoveryScalarInput runner a cutoff solves (w j)
    (fun h => ⟨(props j h).1.1, (props j h).2.1⟩) I.Correct
    (fun h pr ar pv av z result => by
      have heq := I.toRecoveryScalarInput_eq
      have hwh : I.input.toRecoveryScalarInput.wh = I.toRecoveryOriginalScalar.wh :=
        congrArg RecoveryScalarInput.wh heq
      have h' : I.toRecoveryOriginalScalar.input.prepare.isSome = true := by
        rwa [← I.prepare_eq_toRecoveryOriginalScalar]
      have hget : I.input.toRecoveryScalarInput.prepare.get h =
          I.toRecoveryOriginalScalar.input.prepare.get h' :=
        Option.some.inj ((Option.some_get h).trans
          (I.prepare_eq_toRecoveryOriginalScalar.trans (Option.some_get h').symm))
      have hres : recoveryFinishCertifiedScalar I.toRecoveryOriginalScalar.m
          I.toRecoveryOriginalScalar.q I.toRecoveryOriginalScalar.input.generators
          (I.toRecoveryOriginalScalar.input.prepare.get h').1
          (RecoveryScalarInput.coefficients I.toRecoveryOriginalScalar.m.totient
            I.toRecoveryOriginalScalar.input.u₁)
          (I.toRecoveryOriginalScalar.input.prepare.get h').2.1
          (I.toRecoveryOriginalScalar.input.prepare.get h').2.2
          I.toRecoveryOriginalScalar.wx I.toRecoveryOriginalScalar.wy I.toRecoveryOriginalScalar.wh
          pr ar = some z := by
        simp only [← hget, ← hwh, ← heq]
        exact result
      exact I.toRecoveryOriginalScalar.exactOutput promise h' pr ar
        (fun w' e => pv w' (e.trans ((congrArg (fun q => q.2.1) hget).symm.trans (props j h).1.1.symm)))
        (fun w' e => av w' (e.trans ((congrArg (fun q => q.2.2) hget).symm.trans (props j h).2.1.symm)))
        z hres)
  refine ⟨qubits.mono budgetLe, _, W, budgetLe, hW, halts,
    fun r mem occurs => (answers r mem occurs).imp_right fun ⟨z, ran, said⟩ => ⟨z, sure _ ran z rfl, said⟩,
    ?_⟩
  intro cert
  have hprep' : I.toRecoveryOriginalScalar.input.prepare.isSome = true :=
    I.toRecoveryOriginalScalar.certifiable_prepare_isSome cert
  have hprep : I.input.toRecoveryScalarInput.prepare.isSome = true := by
    rwa [I.prepare_eq_toRecoveryOriginalScalar]
  have hget : I.input.toRecoveryScalarInput.prepare.get hprep =
      I.toRecoveryOriginalScalar.input.prepare.get hprep' :=
    Option.some.inj ((Option.some_get hprep).trans
      (I.prepare_eq_toRecoveryOriginalScalar.trans (Option.some_get hprep').symm))
  have hmiss := recoveryScalarRetryRun_prob_miss I.input.toRecoveryScalarInput runner a cutoff solves (w j) hprep
    ⟨(props j hprep).1.1, (props j hprep).2.1⟩ I.Correct
    (fun pr ar pv av => by
      obtain ⟨out, hout, hcorr⟩ := I.toRecoveryOriginalScalar.exactOutput_complete promise cert hprep' pr ar
        (fun w' e => pv w' (e.trans ((congrArg (fun q => q.2.1) hget).symm.trans (props j hprep).1.1.symm)))
        (fun w' e => av w' (e.trans ((congrArg (fun q => q.2.2) hget).symm.trans (props j hprep).2.1.symm)))
      refine ⟨out, ?_, hcorr⟩
      have heq := I.toRecoveryScalarInput_eq
      have hwh : I.input.toRecoveryScalarInput.wh = I.toRecoveryOriginalScalar.wh :=
        congrArg RecoveryScalarInput.wh heq
      simp only [← hget, ← hwh, ← heq] at hout
      exact hout)
  have h716 : (7 / 16 : ENNReal) = ENNReal.ofReal (1 - 9 / 16) := by
    rw [show (1 - 9 / 16 : ℝ) = 7 / 16 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  exact longRuns_outputWeight_ge (x := enc I.input) (levels := ∅) law (by norm_num) (by norm_num) (h716 ▸ hmiss)

set_option maxHeartbeats 2400000 in
/-- Certified two-trial scalar Ring-LWE recovery directly on `RLWEScalarInput`
(intrinsic `DegreeSmooth`). -/
theorem rlweCertifiedTwoTrials_instance_recovery_degree :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (I : RLWEOriginalScalar), I.toRecoveryOriginalScalar.RecoveryPromise →
      ∀ b : ℕ, 2 ≤ b → DegreeSmooth (finrank ℚ I.F) b →
      let κ := (wordsOf I.input).length
      let bound := Real.exp (C * periodSmoothSize I.m b ^ 2) * (1 + (bitSize I.input : ℝ)) ^ E
      QubitsOn P [κ] (wordsOf I.input) bound ∧
      ∃ T W : ℕ, (T : ℝ) ≤ bound ∧ W ≤ T ∧ HaltsOn P [κ] (wordsOf I.input) T ∧
        (∀ r ∈ runs P [κ] T (wordsOf I.input) W, r.weight ≠ 0 →
          r.out = 0 ∨ ∃ z, I.Correct z ∧ Says r.out z) ∧
        (I.toRecoveryOriginalScalar.Certifiable →
          (9 / 16 : ℝ) ≤ outputWeight P [κ] T (wordsOf I.input)
            (fun out : BitVec W => ∃ z, I.Correct z ∧ Says out z)) := by
  classical
  let : Nonempty SmoothTotientInstance := oneFiltrationNonempty
  obtain ⟨filtration, a, cutoff, solves⟩ := smoothTotientInstanceProgram
  obtain ⟨t, runner⟩ := exists_runner filtration
  let Raw := {x : RLWEScalarInput // ∃ I : RLWEOriginalScalar, I.input = x}
  let original (j : Raw) := j.2.choose
  have agrees (j : Raw) : (original j).input = j.val := j.2.choose_spec
  let raw (j : Raw) : RLWEScalarInput := j.val
  have large (j : Raw) : 2 ≤ (raw j).conductor :=
    (congrArg RLWEScalarInput.conductor (agrees j)) ▸ (original j).large
  let : ∀ j : Raw, NeZero (raw j).conductor := fun j => ⟨by have := large j; omega⟩
  have width (j : Raw) : (raw j).a₁.length = (raw j).conductor.totient := by
    change j.val.a₁.length = j.val.conductor.totient
    rw [← agrees j]
    exact (original j).input_width
  let w (j : Raw) (h : (raw j).toRecoveryScalarInput.prepare.isSome = true) :=
    (rlweRawQueryPairInstances (original j) (raw j) (agrees j) h).choose
  have props (j : Raw) (h : (raw j).toRecoveryScalarInput.prepare.isSome = true) :=
    (rlweRawQueryPairInstances (original j) (raw j) (agrees j) h).choose_spec
  have degrees (j : Raw) (h : (raw j).toRecoveryScalarInput.prepare.isSome = true) :
      finrank ℚ (cyclotomicFixedField (w j h).1.witness.K (w j h).1.witness.generators) =
        writtenFieldDegree (raw j).conductor (raw j).generators ∧
      finrank ℚ (cyclotomicFixedField (w j h).2.witness.K (w j h).2.witness.generators) =
        writtenFieldDegree (raw j).conductor (raw j).generators := by
    have gens := RecoveryScalarInput.prepare_generators (raw j).toRecoveryScalarInput h
    exact ⟨recoveryWitness_degree_eq (w j h).1.witness _ (props j h).1.2.1 _
      ((congrArg (fun z : SmoothTotientInput => z.2.1)
        ((w j h).1.witness_input.trans (props j h).1.1)).trans gens.1),
      recoveryWitness_degree_eq (w j h).2.witness _ (props j h).2.2.1 _
      ((congrArg (fun z : SmoothTotientInput => z.2.1)
        ((w j h).2.witness_input.trans (props j h).2.1)).trans gens.2)⟩
  obtain ⟨s, c, tier, compiled⟩ := rlweCertifiedTwoTrialsRun_runs_degree raw large width
    runner a cutoff w (fun j h => (props j h).1) (fun j h => (props j h).2) degrees
  refine ⟨s.prog, c.2, 16 * (c.1 : ℝ) + 64 * c.2 + 1, by positivity, ?_⟩
  intro I promise b hb smooth κ bound
  let j : Raw := ⟨I.input, ⟨I, rfl⟩⟩
  have proof := compiled j κ
  have valid := gives_wordsOf I.input
  obtain ⟨qubits, halts⟩ := proof.halts _ valid.1 valid.begins
  obtain ⟨W, hW, answers, law⟩ := proof.out _ valid.1 valid.begins
  have budgetLe :
      (budgetTime c I.input.conductor (writtenFieldPrimeCap I.input.conductor I.input.generators) κ : ℝ) ≤
        bound :=
    rlweScalarDegreeBudget_bitSize I.input c (b := b) hb (by rwa [I.input_degree])
  have sure := recoveryScalarRetryRun_sure I.input.toRecoveryScalarInput runner a cutoff solves (w j)
    (fun h => ⟨(props j h).1.1, (props j h).2.1⟩) I.Correct
    (fun h pr ar pv av z result => by
      have heq := I.toRecoveryScalarInput_eq
      have hwh : I.input.toRecoveryScalarInput.wh = I.toRecoveryOriginalScalar.wh :=
        congrArg RecoveryScalarInput.wh heq
      have h' : I.toRecoveryOriginalScalar.input.prepare.isSome = true := by
        rwa [← I.prepare_eq_toRecoveryOriginalScalar]
      have hget : I.input.toRecoveryScalarInput.prepare.get h =
          I.toRecoveryOriginalScalar.input.prepare.get h' :=
        Option.some.inj ((Option.some_get h).trans
          (I.prepare_eq_toRecoveryOriginalScalar.trans (Option.some_get h').symm))
      have hres : recoveryFinishCertifiedScalar I.toRecoveryOriginalScalar.m
          I.toRecoveryOriginalScalar.q I.toRecoveryOriginalScalar.input.generators
          (I.toRecoveryOriginalScalar.input.prepare.get h').1
          (RecoveryScalarInput.coefficients I.toRecoveryOriginalScalar.m.totient
            I.toRecoveryOriginalScalar.input.u₁)
          (I.toRecoveryOriginalScalar.input.prepare.get h').2.1
          (I.toRecoveryOriginalScalar.input.prepare.get h').2.2
          I.toRecoveryOriginalScalar.wx I.toRecoveryOriginalScalar.wy I.toRecoveryOriginalScalar.wh
          pr ar = some z := by
        simp only [← hget, ← hwh, ← heq]
        exact result
      exact I.toRecoveryOriginalScalar.exactOutput promise h' pr ar
        (fun w' e => pv w' (e.trans ((congrArg (fun q => q.2.1) hget).symm.trans (props j h).1.1.symm)))
        (fun w' e => av w' (e.trans ((congrArg (fun q => q.2.2) hget).symm.trans (props j h).2.1.symm)))
        z hres)
  refine ⟨qubits.mono budgetLe, _, W, budgetLe, hW, halts,
    fun r mem occurs => (answers r mem occurs).imp_right fun ⟨z, ran, said⟩ => ⟨z, sure _ ran z rfl, said⟩,
    ?_⟩
  intro cert
  have hprep' : I.toRecoveryOriginalScalar.input.prepare.isSome = true :=
    I.toRecoveryOriginalScalar.certifiable_prepare_isSome cert
  have hprep : I.input.toRecoveryScalarInput.prepare.isSome = true := by
    rwa [I.prepare_eq_toRecoveryOriginalScalar]
  have hget : I.input.toRecoveryScalarInput.prepare.get hprep =
      I.toRecoveryOriginalScalar.input.prepare.get hprep' :=
    Option.some.inj ((Option.some_get hprep).trans
      (I.prepare_eq_toRecoveryOriginalScalar.trans (Option.some_get hprep').symm))
  have hmiss := recoveryScalarRetryRun_prob_miss I.input.toRecoveryScalarInput runner a cutoff solves (w j) hprep
    ⟨(props j hprep).1.1, (props j hprep).2.1⟩ I.Correct
    (fun pr ar pv av => by
      obtain ⟨out, hout, hcorr⟩ := I.toRecoveryOriginalScalar.exactOutput_complete promise cert hprep' pr ar
        (fun w' e => pv w' (e.trans ((congrArg (fun q => q.2.1) hget).symm.trans (props j hprep).1.1.symm)))
        (fun w' e => av w' (e.trans ((congrArg (fun q => q.2.2) hget).symm.trans (props j hprep).2.1.symm)))
      refine ⟨out, ?_, hcorr⟩
      have heq := I.toRecoveryScalarInput_eq
      have hwh : I.input.toRecoveryScalarInput.wh = I.toRecoveryOriginalScalar.wh :=
        congrArg RecoveryScalarInput.wh heq
      simp only [← hget, ← hwh, ← heq] at hout
      exact hout)
  have h716 : (7 / 16 : ENNReal) = ENNReal.ofReal (1 - 9 / 16) := by
    rw [show (1 - 9 / 16 : ℝ) = 7 / 16 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  exact longRuns_outputWeight_ge (x := enc I.input) (levels := ∅) law (by norm_num) (by norm_num) (h716 ▸ hmiss)

end PrimeFiltration
