import PrimeFiltration.RecoveryWrittenGraph
import PrimeFiltration.RecoveryWrittenTrial

namespace PrimeFiltration

open QL QL.P01 Matrix Module NumberField Crypto

/-- The original two samples in ambient power coordinates. The input also
contains the conductor, modulus, subgroup generators, and squared weights. -/
abbrev RecoveryScalarInput :=
  ℕ × ℕ × List ℕ × List ℚ × List ℚ × List ℚ × List ℚ × ℚ × ℚ × ℚ

namespace RecoveryScalarInput

abbrev conductor (x : RecoveryScalarInput) := x.1
abbrev modulus (x : RecoveryScalarInput) := x.2.1
abbrev generators (x : RecoveryScalarInput) := x.2.2.1
abbrev a₁ (x : RecoveryScalarInput) := x.2.2.2.1
abbrev a₂ (x : RecoveryScalarInput) := x.2.2.2.2.1
abbrev u₁ (x : RecoveryScalarInput) := x.2.2.2.2.2.1
abbrev u₂ (x : RecoveryScalarInput) := x.2.2.2.2.2.2.1
abbrev wx (x : RecoveryScalarInput) := x.2.2.2.2.2.2.2.1
abbrev wh (x : RecoveryScalarInput) := x.2.2.2.2.2.2.2.2.1
abbrev wy (x : RecoveryScalarInput) := x.2.2.2.2.2.2.2.2.2

def coefficients (n : ℕ) (l : List ℚ) : Fin n → ℚ := fun j => l.getD j.val 0

theorem coefficients_poly {Γ : Ctx} {n : Γ.ι → ℕ} {l : Γ.ι → List ℚ}
    (hn : PolyU Γ n) (hl : Poly Γ l) :
    Poly Γ fun i => coefficients (n i) (l i) :=
  Poly.lam (PolyEnum.fin hn) (hl.weaken.list_getD Poly.var.fin_val (QL.Poly.const 0))

theorem conductor_poly {Γ : Ctx} {x : Γ.ι → RecoveryScalarInput} (hx : Poly Γ x)
    (width : ∀ i, (x i).a₁.length = (x i).conductor.totient) :
    PolyU Γ fun i => (x i).conductor := by
  have ht : PolyU Γ fun i => (x i).conductor.totient :=
    hx.snd.snd.snd.fst.un_length.congr fun i => congrArg UnaryNumber.mk (width i)
  exact PolyU.of_bd hx.fst (((Poly.un_const 2).un_mul (ht.un_pow 2)).bd.of_le fun i =>
    conductor_le_two_totient_sq (x i).conductor)

noncomputable def prepareAt (x : RecoveryScalarInput) (n : ℕ) [NeZero x.conductor] :
    Option ((Fin n → ℚ) × SmoothTotientInput × SmoothTotientInput) :=
  recoveryPrepareScalarAt x.conductor n x.modulus x.generators
    (coefficients n x.a₁) (coefficients n x.a₂) (coefficients n x.u₁) (coefficients n x.u₂)
    x.wx x.wh x.wy

noncomputable def prepare (x : RecoveryScalarInput) [NeZero x.conductor] :=
  x.prepareAt x.conductor.totient

theorem prepare_poly {Γ : Ctx} {x : Γ.ι → RecoveryScalarInput} [∀ i, NeZero (x i).conductor]
    (hx : Poly Γ x) (hm : PolyU Γ fun i => (x i).conductor) :
    Poly Γ fun i => (x i).prepare := by
  have n := Poly.un_totient hm
  exact recoveryPrepareScalar_poly hm hx.snd.fst hx.snd.snd.fst
    (coefficients_poly n hx.snd.snd.snd.fst)
    (coefficients_poly n hx.snd.snd.snd.snd.fst)
    (coefficients_poly n hx.snd.snd.snd.snd.snd.fst)
    (coefficients_poly n hx.snd.snd.snd.snd.snd.snd.fst)
    hx.snd.snd.snd.snd.snd.snd.snd.fst hx.snd.snd.snd.snd.snd.snd.snd.snd.fst
    hx.snd.snd.snd.snd.snd.snd.snd.snd.snd

/-- Both computed queries keep the original fixed-field generators. -/
theorem prepare_generators (x : RecoveryScalarInput) [NeZero x.conductor]
    (h : x.prepare.isSome = true) :
    (x.prepare.get h).2.1.2.1 = x.generators ∧
      (x.prepare.get h).2.2.2.1 = x.generators := by
  have eq := (Option.some_get h).symm
  unfold prepare prepareAt recoveryPrepareScalarAt at eq
  obtain ⟨v,_,read⟩ := Option.map_eq_some_iff.mp eq
  rcases v with ⟨t,A,u⟩
  exact ⟨congrArg (fun p => p.2.1.2.1) read.symm,
    congrArg (fun p => p.2.2.2.1) read.symm⟩

end RecoveryScalarInput

open OneField

local notation "Rows" => List (List (List ℤ))

private theorem recoveryInstance_input_injective : Function.Injective SmoothTotientInstance.input := by
  intro ⟨q, hq⟩ ⟨r, hr⟩ same
  cases same
  rfl

theorem recoveryWitness_degree_eq (w : SmoothTotientWitness) (m : ℕ) [NeZero m]
    (hm : w.m = m) (gs : List ℕ) (hg : w.input.2.1 = gs) :
    finrank ℚ (cyclotomicFixedField w.K w.generators) = writtenFieldDegree m gs := by
  subst m
  rw [← hg, w.input_exponents]
  exact (writtenFieldDegree_eq w.root w.generators).symm

/-- Raw-sample execution. A failed normal form produces failure before
making either filtration call. -/
noncomputable def recoveryScalarRun
    (t : ∀ q, Alg runSig (clockSig.Answer q)) (a : ℕ) (cutoff : ℕ × ℕ)
    (x : RecoveryScalarInput) [NeZero x.conductor]
    (w : x.prepare.isSome = true → SmoothTotientInstance × SmoothTotientInstance) :
    Alg runSig (Option (List ℤ)) :=
  if h : x.prepare.isSome = true then
    let result := x.prepare.get h
    let Q := w h
    recoveryWrittenTwoTrials t result.2.1 result.2.2
      (budgetTime cutoff (2^(Q.1.workRoom a).size) 1 (wordsOf result.2.1).length)
      (budgetTime cutoff (2^(Q.2.workRoom a).size) 1 (wordsOf result.2.2).length)
      (fun p q => p.bind fun pub => q.bind fun aug =>
        recoveryFinishCertifiedScalar x.conductor x.modulus x.generators result.1
          (RecoveryScalarInput.coefficients x.conductor.totient x.u₁) result.2.1 result.2.2 x.wx x.wy x.wh pub aug)
  else .pure none

/-- Uniform worst-case compilation from the written original samples.
The witnesses identify the queries computed by the preprocessor. -/
theorem recoveryScalarRun_runs {ι : Type} (x : ι → RecoveryScalarInput)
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
      Long.Runs s κ (enc (x i)) (recoveryScalarRun t a cutoff (x i) (w i))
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
    have equality : (⟨(u j).witness.input,⟨(u j).witness,rfl⟩⟩ : SmoothTotientInstance) = u j :=
      by
        apply recoveryInstance_input_injective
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
  have paired := recoveryWrittenClockedPair_prompt runner a cutoff (finish := finish) hx hy
    (rooms (fun j => (w j.1 j.2).1) fun j => (wx j.1 j.2).2)
    (rooms (fun j => (w j.1 j.2).2) fun j => (wy j.1 j.2).2) post
  have success : Long.Prompt Δ (fun j => recoveryScalarRun t a cutoff (x j.1) (w j.1)) := by
    refine paired.congr fun j => ?_
    rw [recoveryScalarRun, dite_eq_left j.2, (wx j.1 j.2).1, (wy j.1 j.2).1]
  have failure : Long.Prompt (Γ.sub fun i => ¬ R i)
      (fun j => recoveryScalarRun t a cutoff (x j.1) (w j.1)) :=
    (Timed.pure (QL.Poly.const (none : Option (List ℤ)))).congr fun j => by
      rw [recoveryScalarRun, dite_eq_right j.2]
  have prompt : Long.Prompt Γ (fun i => recoveryScalarRun t a cutoff (x i) (w i)) :=
    (Timed.ite prep.option_isSome.eq_true success failure).congr fun i => by split <;> rfl
  have exponent := hm₀.toPoly.budgetExp hb₀.toPoly
  obtain ⟨s,c,tier,run⟩ := prompt.performs_self 1 (fun i => (totientPrimeCap_two_le (m i)).trans' (by decide))
    exponent (fun _ => le_rfl) (fun i => by rw [pow_one]; rfl) exponent.indifferent
  exact ⟨s,c,tier,run⟩

theorem recoveryScalarRun_runs_degree {ι : Type} (x : ι → RecoveryScalarInput)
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
      Long.Runs s κ (enc (x i)) (recoveryScalarRun t a cutoff (x i) (w i))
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
    have equality : (⟨(u j).witness.input,⟨(u j).witness,rfl⟩⟩ : SmoothTotientInstance) = u j :=
      by
        apply recoveryInstance_input_injective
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
  have paired := recoveryWrittenClockedPair_prompt runner a cutoff (finish := finish) hx hy
    (rooms (fun j => (w j.1 j.2).1) fun j => ⟨(wx j.1 j.2).2.1,(wx j.1 j.2).2.2,(degrees j.1 j.2).1⟩)
    (rooms (fun j => (w j.1 j.2).2) fun j => ⟨(wy j.1 j.2).2.1,(wy j.1 j.2).2.2,(degrees j.1 j.2).2⟩) post
  have success : Long.Prompt Δ (fun j => recoveryScalarRun t a cutoff (x j.1) (w j.1)) := by
    refine paired.congr fun j => ?_
    rw [recoveryScalarRun, dite_eq_left j.2, (wx j.1 j.2).1, (wy j.1 j.2).1]
  have failure : Long.Prompt (Γ.sub fun i => ¬ R i)
      (fun j => recoveryScalarRun t a cutoff (x j.1) (w j.1)) :=
    (Timed.pure (QL.Poly.const (none : Option (List ℤ)))).congr fun j => by
      rw [recoveryScalarRun, dite_eq_right j.2]
  have prompt : Long.Prompt Γ (fun i => recoveryScalarRun t a cutoff (x i) (w i)) :=
    (Timed.ite prep.option_isSome.eq_true success failure).congr fun i => by split <;> rfl
  have exponent := hm₀.toPoly.budgetExp hb₀.toPoly
  obtain ⟨s,c,tier,run⟩ := prompt.performs_self 1 (fun i => (degreePrimeCap_two_le (writtenFieldDegree (m i) (x i).generators)).trans' (by decide))
    exponent (fun _ => le_rfl) (fun i => by rw [pow_one]; rfl) exponent.indifferent
  exact ⟨s,c,tier,run⟩

/-- Transfer the exact filtration guarantees to the raw-sample computation.
Only successful postprocessing of two exact chains can produce an output. -/
theorem recoveryScalarRun_sure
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
    (recoveryScalarRun t a cutoff x w).Sure runLaws.ans (fun o => ∀ z, o = some z → good z) := by
  unfold recoveryScalarRun
  split
  next h =>
    have hs₁ := solves (w h).1 (wordsOf (w h).1.input).length
    have hs₂ := solves (w h).2 (wordsOf (w h).2.input).length
    rw [(queries h).1] at hs₁
    rw [(queries h).2] at hs₂
    refine recoveryWrittenTwoTrials_sure runner hs₁ le_rfl hs₂ le_rfl _ good ?_
    intro pub aug vp va z output
    cases pub with
    | none => simp at output
    | some pr =>
      cases aug with
      | none => simp at output
      | some ar => exact readout h pr ar (vp pr (by simp)) (va ar (by simp)) z output
  next =>
    exact Alg.Sure.pure (fun _ eq => by cases eq)

/-- On the original word encoding, the bound from compilation is bounded
by the manuscript's smoothness factor times a fixed polynomial in bit length. -/
theorem recoveryScalarBudget_bitSize (x : RecoveryScalarInput) [NeZero x.conductor]
    (c : ℕ × ℕ) {b : ℕ} (hb : 2 ≤ b) (smooth : TotientSmooth x.conductor b) :
    (budgetTime c x.conductor (totientPrimeCap x.conductor) (wordsOf x).length : ℝ) ≤
      Real.exp ((16*(c.1 : ℝ)+64*c.2+1) * periodSmoothSize x.conductor b ^ 2) *
        (1+(bitSize x : ℝ)) ^ c.2 := by
  refine (recoveryBudgetTime_le c (totientPrimeCap_two_le _) ).trans ?_
  gcongr
  · exact zero_le_one.trans (periodSmoothSize_one_le (NeZero.pos x.conductor) (totientPrimeCap_two_le _))
  · exact periodSmoothSize_mono (NeZero.pos x.conductor) (totientPrimeCap_le hb smooth)
  · exact length_wordsOf_le_bitSize x

theorem recoveryScalarDegreeBudget_bitSize (x : RecoveryScalarInput) [NeZero x.conductor]
    (c : ℕ × ℕ) {b : ℕ} (hb : 2 ≤ b)
    (smooth : DegreeSmooth (writtenFieldDegree x.conductor x.generators) b) :
    (budgetTime c x.conductor (writtenFieldPrimeCap x.conductor x.generators) (wordsOf x).length : ℝ) ≤
      Real.exp ((16*(c.1 : ℝ)+64*c.2+1) * periodSmoothSize x.conductor b ^ 2) *
        (1+(bitSize x : ℝ)) ^ c.2 := by
  refine (recoveryBudgetTime_le c (degreePrimeCap_two_le _) ).trans ?_
  gcongr
  · exact zero_le_one.trans (periodSmoothSize_one_le (NeZero.pos x.conductor) (degreePrimeCap_two_le _))
  · exact periodSmoothSize_mono (NeZero.pos x.conductor) (degreePrimeCap_le hb smooth)
  · exact length_wordsOf_le_bitSize x

section OriginalSamples

variable {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K] {ζ : K}

/-- Encode integral lifts of the original modular samples in the ambient
power basis used by the filtration implementation. -/
noncomputable abbrev RecoveryScalarInput.ofSamples (root : IsPrimitiveRoot ζ m)
    (gs : List (ZMod m)ˣ) (q : ℕ)
    (a₁ a₂ u₁ u₂ : 𝓞 (cyclotomicFixedField K gs)) (wx wh wy : ℚ) : RecoveryScalarInput :=
  let F := cyclotomicFixedField K gs
  let write (x : 𝓞 F) := ambientPowerCoords root (((x : F) : K))
  (m,q,gs.map fun g => g.val.val, write a₁, write a₂, write u₁, write u₂, wx,wh,wy)

theorem RecoveryScalarInput.ofSamples_width (root : IsPrimitiveRoot ζ m)
    (gs : List (ZMod m)ˣ) (q : ℕ)
    (a₁ a₂ u₁ u₂ : 𝓞 (cyclotomicFixedField K gs)) (wx wh wy : ℚ) :
    (RecoveryScalarInput.ofSamples root gs q a₁ a₂ u₁ u₂ wx wh wy).a₁.length = m.totient := by
  change (List.ofFn fun j => (root.powerBasis ℚ).basis.repr
    (((a₁ : cyclotomicFixedField K gs) : K)) j).length = _
  rw [List.length_ofFn]
  exact (root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank m K)

theorem RecoveryScalarInput.ofSamples_prepareAt (root : IsPrimitiveRoot ζ m)
    (gs : List (ZMod m)ˣ) (q : ℕ)
    (a₁ a₂ u₁ u₂ : 𝓞 (cyclotomicFixedField K gs)) (wx wh wy : ℚ) :
    let x := RecoveryScalarInput.ofSamples root gs q a₁ a₂ u₁ u₂ wx wh wy
    let F := cyclotomicFixedField K gs
    let b := root.powerBasis ℚ
    let write (z : 𝓞 F) := b.basis.equivFun (((z : F) : K))
    x.prepareAt b.dim = recoveryPrepareScalarAt m b.dim q (gs.map fun g => g.val.val)
      (write a₁) (write a₂) (write u₁) (write u₂) wx wh wy := by
  intro x F b write
  have read (z : 𝓞 F) :
      RecoveryScalarInput.coefficients b.dim (ambientPowerCoords root (((z : F) : K))) =
        write z := by
    funext j
    change (List.ofFn fun i => b.basis.repr (((z : F) : K)) i).getD j.val 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt), List.getElem_ofFn]
    rfl
  change recoveryPrepareScalarAt m b.dim q (gs.map fun g => g.val.val)
    (RecoveryScalarInput.coefficients b.dim (ambientPowerCoords root (((a₁ : F) : K))))
    (RecoveryScalarInput.coefficients b.dim (ambientPowerCoords root (((a₂ : F) : K))))
    (RecoveryScalarInput.coefficients b.dim (ambientPowerCoords root (((u₁ : F) : K))))
    (RecoveryScalarInput.coefficients b.dim (ambientPowerCoords root (((u₂ : F) : K)))) wx wh wy = _
  rw [read a₁, read a₂, read u₁, read u₂]

/-- The actual binary sample preprocessor has precisely the expected
normal-form success condition, and its two returned strings have exact
filtration witnesses of ranks two and three. -/
theorem RecoveryScalarInput.ofSamples_queries (root : IsPrimitiveRoot ζ m)
    (hm : 2 ≤ m) (gs : List (ZMod m)ˣ) {q : ℕ} (hq : q ≠ 0)
    (a₁ a₂ u₁ u₂ : 𝓞 (cyclotomicFixedField K gs)) (wx wh wy : ℚ)
    (hx : 0 < wx) (hh : 0 < wh) (hy : 0 < wy) :
    let x := RecoveryScalarInput.ofSamples root gs q a₁ a₂ u₁ u₂ wx wh wy
    (x.prepare.isSome ↔ IsUnit (primeReduce (cyclotomicFixedField K gs) q a₁)) ∧
    ∀ h : x.prepare.isSome = true,
      let p := x.prepare.get h
      ∃ u v : SmoothTotientWitness, u.input = p.2.1 ∧ v.input = p.2.2 ∧
        u.m = m ∧ v.m = m ∧ u.rank = 2 ∧ v.rank = 3 := by
  intro x
  let F := cyclotomicFixedField K gs
  let b := root.powerBasis ℚ
  let write (z : 𝓞 F) := b.basis.equivFun (((z : F) : K))
  have width : b.dim = m.totient := b.finrank.symm.trans (IsCyclotomicExtension.Rat.finrank m K)
  let out := recoveryPrepareScalarAt m b.dim q (gs.map fun g => g.val.val)
    (write a₁) (write a₂) (write u₁) (write u₂) wx wh wy
  have same : x.prepareAt b.dim = out :=
    RecoveryScalarInput.ofSamples_prepareAt root gs q a₁ a₂ u₁ u₂ wx wh wy
  have queryEq : x.prepare.map Prod.snd = out.map Prod.snd := by
    change (x.prepareAt m.totient).map Prod.snd = _
    rw [← width, same]
  obtain ⟨unit, spec⟩ := recoveryPrepareScalar_valid root hm gs hq a₁ a₂ u₁ u₂ wx wh wy hx hh hy
  have success := congrArg Option.isSome queryEq
  simp only [Option.isSome_map] at success
  refine ⟨success ▸ unit, ?_⟩
  intro h p
  have got : x.prepare = some p := (Option.some_get h).symm
  rw [got, Option.map_some] at queryEq
  obtain ⟨⟨inv,pub,aug⟩, written, equal⟩ := Option.map_eq_some_iff.mp queryEq.symm
  obtain ⟨_,_,_,_,u,v,eu,ev,ru,rv,mu,mv⟩ := spec inv pub aug written
  have pu : u.input = p.2.1 := eu.trans (congrArg Prod.fst equal)
  have pv : v.input = p.2.2 := ev.trans (congrArg Prod.snd equal)
  exact ⟨u,v,pu,pv,mu,mv,ru,rv⟩

end OriginalSamples

end PrimeFiltration
