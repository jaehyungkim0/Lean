import SubexponentialFiltration.SubexpParams
import SubexponentialFiltration.Complete
import PrimeFiltration.OneFiltrationScalarInput

namespace SubexponentialFiltration

open QL QL.Alg QL.Common QL.P01 QL.Sampler QL.Tape Crypto PrimeFiltration
  PrimeFiltration.OneField Matrix Module NumberField ResourceGrowth
open scoped ENNReal

/-! ## 1. Three-branch weight mapping on `RLWEScalarInput` -/

/-- Embed a subexponential Theorem 1 scalar Ring-LWE input into `RecoveryScalarInput`
with the three-branch error energy weight `(1, 2 U, 1)`. -/
noncomputable def toSubexpRecoveryScalarInput (x : RLWEScalarInput) [NeZero x.conductor] :
    RecoveryScalarInput :=
  let d := writtenFieldDegree x.conductor x.generators
  let wh : ℚ := (2 * subexpErrorEnergyCap x.conductor d x.errorBound : ℕ)
  (x.conductor, x.modulus, x.generators, x.a₁, x.a₂, x.u₁, x.u₂, (1 : ℚ), wh, (1 : ℚ))

instance (x : RLWEScalarInput) [NeZero x.conductor] :
    NeZero (toSubexpRecoveryScalarInput x).conductor :=
  inferInstanceAs (NeZero x.conductor)

theorem toSubexpRecoveryScalarInput_poly {Γ : Ctx} {x : Γ.ι → RLWEScalarInput}
    [∀ i, NeZero (x i).conductor]
    (hx : Poly Γ x) (hm : PolyU Γ fun i => (x i).conductor) :
    Poly Γ fun i => toSubexpRecoveryScalarInput (x i) := by
  let hd := (writtenFieldDegree_poly hm hx.snd.snd.fst).toPoly
  let htot := (Poly.un_totient hm).toPoly
  let hH := hx.snd.snd.snd.snd.snd.snd.snd
  let hH2 : Poly Γ fun i => (x i).errorBound ^ 2 :=
    (hH.nat_mul hH).congr fun _ => (pow_two _).symm
  let hpow : Poly Γ fun i => 2 ^ ((x i).conductor.size - 1) :=
    (QL.Poly.const 2).nat_pow ((Poly.un_size hm.toPoly).un_sub (.un_const 1))
  let hpow2 : Poly Γ fun i => 0 < (x i).conductor ∧ (x i).conductor = 2 ^ ((x i).conductor.size - 1) :=
    ((QL.Poly.const 0).nat_lt hx.fst).and' (hx.fst.eq hpow)
  let hdeq : Poly Γ fun i => writtenFieldDegree (x i).conductor (x i).generators = (x i).conductor.totient :=
    hd.eq htot
  let hbranch1 := htot.nat_mul hH2
  let hbranch2 := hx.fst.nat_mul hH2
  let hbranch3 := ((hx.fst.nat_mul htot).nat_mul hd).nat_mul hH2
  let hcap : Poly Γ fun i =>
      subexpErrorEnergyCap (x i).conductor (writtenFieldDegree (x i).conductor (x i).generators)
        (x i).errorBound :=
    (Poly.ite' hdeq (Poly.ite' hpow2 hbranch1 hbranch2) hbranch3).congr fun i => by
      unfold subexpErrorEnergyCap isPow2Nat
      by_cases h1 : writtenFieldDegree (x i).conductor (x i).generators = (x i).conductor.totient
      · by_cases h2 : 0 < (x i).conductor ∧ (x i).conductor = 2 ^ ((x i).conductor.size - 1)
        · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h2, decide_eq_true h2, ite_eq_left rfl]
        · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, decide_eq_false h2, ite_eq_right Bool.false_ne_true]
      · rw [ite_eq_right h1, ite_eq_right h1]
  let wh : Poly Γ fun i =>
      ((2 * subexpErrorEnergyCap (x i).conductor
        (writtenFieldDegree (x i).conductor (x i).generators) (x i).errorBound : ℕ) : ℚ) :=
    ((QL.Poly.const 2).nat_mul hcap).rat_natCast
  exact hx.fst.mk (hx.snd.fst.mk (hx.snd.snd.fst.mk (hx.snd.snd.snd.fst.mk
    (hx.snd.snd.snd.snd.fst.mk (hx.snd.snd.snd.snd.snd.fst.mk
      (hx.snd.snd.snd.snd.snd.snd.fst.mk ((QL.Poly.const (1 : ℚ)).mk
        (wh.mk (QL.Poly.const (1 : ℚ))))))))))

/-! ## 2. `SubexpRLWEOriginalScalar` structure & algebraic bridge -/

/-- A scalar Ring-LWE instance for subexponential Theorem 1: two samples in a
cyclotomic subfield `F = ℚ(ζ_m)^G` with conductor `m ≥ 3`, modulus `q ≥ 2`,
and error bound `H ≥ 1`. -/
structure SubexpRLWEOriginalScalar where
  m : ℕ
  large : 3 ≤ m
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

attribute [instance] SubexpRLWEOriginalScalar.field SubexpRLWEOriginalScalar.number
  SubexpRLWEOriginalScalar.cycl SubexpRLWEOriginalScalar.nonzero

namespace SubexpRLWEOriginalScalar

variable (I : SubexpRLWEOriginalScalar)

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

/-- Associated `RecoveryOriginalScalar` with subexponential Theorem 1 weights
`wx = 1`, `wh = 2 U`, `wy = 1`. -/
noncomputable def toRecoveryOriginalScalar : RecoveryOriginalScalar where
  m := I.m
  large := le_trans (by decide : 2 ≤ 3) I.large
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
  wh := (2 * subexpErrorEnergyCap I.m (Module.finrank ℚ I.F) I.H : ℕ)
  wy := 1
  hx := zero_lt_one
  hh := by
    have hdeg : 1 ≤ Module.finrank ℚ I.F := Module.finrank_pos
    have hpos := subexpErrorEnergyCap_pos I.large hdeg I.hH
    exact_mod_cast (show 0 < 2 * subexpErrorEnergyCap I.m (Module.finrank ℚ I.F) I.H by omega)
  hy := zero_lt_one

theorem toSubexpRecoveryScalarInput_eq :
    toSubexpRecoveryScalarInput I.input = I.toRecoveryOriginalScalar.input := by
  unfold toSubexpRecoveryScalarInput input toRecoveryOriginalScalar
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
    (toSubexpRecoveryScalarInput I.input).prepare = I.toRecoveryOriginalScalar.input.prepare := by
  unfold RecoveryScalarInput.prepare RecoveryScalarInput.prepareAt
  dsimp only [toSubexpRecoveryScalarInput, input, toRecoveryOriginalScalar,
    RecoveryOriginalScalar.input, RecoveryScalarInput.ofSamples]
  rw [writtenFieldDegree_eq I.root I.gs]

theorem isolated_prepare_isSome (iso : I.Isolated) :
    (toSubexpRecoveryScalarInput I.input).prepare.isSome = true := by
  rw [I.prepare_eq_toRecoveryOriginalScalar]
  have hq : I.q ≠ 0 := by have := I.modulus; omega
  have iff := (RecoveryScalarInput.ofSamples_queries I.root (le_trans (by decide : 2 ≤ 3) I.large)
    I.gs hq I.a₁ I.a₂ I.u₁ I.u₂
    I.toRecoveryOriginalScalar.wx I.toRecoveryOriginalScalar.wh I.toRecoveryOriginalScalar.wy
    I.toRecoveryOriginalScalar.hx I.toRecoveryOriginalScalar.hh I.toRecoveryOriginalScalar.hy).1
  obtain ⟨t, ht, _⟩ := iso
  exact iff.mpr (isUnit_iff_exists_inv.mpr ⟨primeReduce I.F I.q t, ht⟩)

set_option maxHeartbeats 2400000 in
private theorem exactOutputAt (iso : I.Isolated) (n : ℕ)
    (dim : n = (I.root.powerBasis ℚ).dim)
    (p : (Fin n → ℚ) × SmoothTotientInput × SmoothTotientInput)
    (prep : I.toRecoveryOriginalScalar.input.prepareAt n = some p)
    (augmentedRows : PeriodFiltrationRows)
    (augmentedExact : ∀ w : SmoothTotientWitness, w.input = p.2.2 →
      IsFiltrationInBasis w.lattice w.basis augmentedRows) :
    ∃ z, recoveryFinishScalarAt I.m n I.q I.input.generators p.1
      (RecoveryScalarInput.coefficients n I.input.u₁) p.2.2 augmentedRows = some z ∧
      I.Correct z := by
  subst n
  let R := I.toRecoveryOriginalScalar
  let b := I.root.powerBasis ℚ
  have hq : I.q ≠ 0 := by have := I.modulus; omega
  have spec := (recoveryPrepareScalar_valid I.root (le_trans (by decide : 2 ≤ 3) I.large)
    I.gs hq I.a₁ I.a₂ I.u₁ I.u₂ R.wx R.wh R.wy R.hx R.hh R.hy).2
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
    ⟨I.m, le_trans (by decide : 2 ≤ 3) I.large, I.K, I.ζ, I.root, I.gs, 3, by decide, _, Y, γ, H,
      Y.rk_fin, gramY⟩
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
    (h : (toSubexpRecoveryScalarInput I.input).prepare.isSome = true)
    (augmentedRows : PeriodFiltrationRows)
    (augmentedExact : ∀ w : SmoothTotientWitness,
      w.input = ((toSubexpRecoveryScalarInput I.input).prepare.get h).2.2 →
      IsFiltrationInBasis w.lattice w.basis augmentedRows) :
    ∃ z, recoveryFinishScalar I.m I.q I.input.generators
      ((toSubexpRecoveryScalarInput I.input).prepare.get h).1
      (RecoveryScalarInput.coefficients I.m.totient I.input.u₁)
      ((toSubexpRecoveryScalarInput I.input).prepare.get h).2.2 augmentedRows = some z ∧
      I.Correct z := by
  have eq : I.toRecoveryOriginalScalar.input.prepareAt I.m.totient =
      some ((toSubexpRecoveryScalarInput I.input).prepare.get h) := by
    change I.toRecoveryOriginalScalar.input.prepare = _
    rw [← I.prepare_eq_toRecoveryOriginalScalar]
    exact (Option.some_get h).symm
  exact I.exactOutputAt iso I.m.totient
    ((IsCyclotomicExtension.Rat.finrank I.m I.K).symm.trans (I.root.powerBasis ℚ).finrank)
    _ eq augmentedRows augmentedExact

theorem queryInstance
    (h : (toSubexpRecoveryScalarInput I.input).prepare.isSome = true) :
    ∃ w : CappedInstance 3,
      w.1.input = ((toSubexpRecoveryScalarInput I.input).prepare.get h).2.2 ∧
      w.1.origin.conductor = I.m.lcm 4 := by
  have h' : I.toRecoveryOriginalScalar.input.prepare.isSome = true := by
    rwa [← I.prepare_eq_toRecoveryOriginalScalar]
  obtain ⟨_, v, _, ev, _, mv, _, rv⟩ :=
    (RecoveryScalarInput.ofSamples_queries I.root (le_trans (by decide : 2 ≤ 3) I.large) I.gs
      (show I.q ≠ 0 by have := I.modulus; omega) I.a₁ I.a₂ I.u₁ I.u₂
      I.toRecoveryOriginalScalar.wx I.toRecoveryOriginalScalar.wh I.toRecoveryOriginalScalar.wy
      I.toRecoveryOriginalScalar.hx I.toRecoveryOriginalScalar.hh I.toRecoveryOriginalScalar.hy).2 h'
  have peq : (I.toRecoveryOriginalScalar.input.prepare.get h').2.2 =
      ((toSubexpRecoveryScalarInput I.input).prepare.get h).2.2 := by
    exact congrArg (fun q => q.2.2) (Option.some.inj
      ((Option.some_get h').trans
        (I.prepare_eq_toRecoveryOriginalScalar.symm.trans (Option.some_get h).symm)))
  let inst : SmoothTotientInstance := ⟨v.input, ⟨v, rfl⟩⟩
  have eqR : inst.rank ≤ 3 := by
    have h1 : inst.rank = v.rank := rfl
    omega
  have eqC : inst.origin.conductor = I.m.lcm 4 := by
    change inst.input.1.lcm 4 = I.m.lcm 4
    have h1 : inst.input.1 = v.m := rfl
    rw [h1, mv]
  exact ⟨⟨inst, eqR⟩, ev.trans peq, eqC⟩

end SubexpRLWEOriginalScalar

/-! ## 3. Helper lemmas for `badWritten` and `ResourceGrowth` -/

open Classical in
theorem badWritten_true_bitsOf {α : Type} [Enc α] {W : ℕ} {good : BitVec W → Prop} {z : α}
    (hfit : bitSize z < W) (hgood : ∀ r : BitVec W, Says r z → good r) :
    badWritten W good (true :: bitsOf z) = 0 := by
  unfold badWritten
  rw [ite_eq_left]
  intro r eq
  apply hgood r
  show true :: bitsOf z <+: bitList r
  rw [List.prefix_iff_eq_take]
  have hlen : (true :: bitsOf z).length ≤ W := by
    simpa [bitSize] using Nat.succ_le_of_lt hfit
  apply List.ext_getElem
  · simp [bitList]
    exact hfit
  · intro j hj1 hj2
    have hjW : j < W := lt_of_lt_of_le hj1 hlen
    have heq := eq j hjW hj1
    rw [List.getD_eq_getElem _ _ hj1] at heq
    rw [List.getElem_take]
    simpa [bitList, BitVec.getLsbD_eq_getElem, hjW] using heq.symm

theorem ResourceGrowth.comp_poly {ι : Type} {f b b' : ι → ℝ} {u : ι → ℕ}
    (hu : ResourceGrowth f b' u) (hf : ∀ i, 1 ≤ f i) (hb : ∀ i, 0 ≤ b i)
    (hb' : ∀ i, 0 ≤ b' i)
    {C₀ : ℝ} {d₀ : ℕ} (hC₀ : 1 ≤ C₀) (hle : ∀ i, b' i ≤ C₀ * (1 + b i) ^ d₀) :
    ResourceGrowth f b u := by
  obtain ⟨A, e, hA, bound⟩ := hu
  refine ⟨A + (2 * C₀) ^ e, d₀ * e, by positivity, fun i => ?_⟩
  have hbi : 0 ≤ b i := hb i
  have hb'i : 0 ≤ b' i := hb' i
  have hpow : (1 : ℝ) ≤ (1 + b i) ^ d₀ := one_le_pow₀ (by linarith)
  have h1 : 1 + b' i ≤ 2 * C₀ * (1 + b i) ^ d₀ := by
    have hle' := hle i
    nlinarith
  have h2 : (1 + b' i) ^ e ≤ (2 * C₀) ^ e * (1 + b i) ^ (d₀ * e) := by
    calc
      (1 + b' i) ^ e ≤ (2 * C₀ * (1 + b i) ^ d₀) ^ e := pow_le_pow_left₀ (by linarith) h1 e
      _ = (2 * C₀) ^ e * (1 + b i) ^ (d₀ * e) := by rw [mul_pow, ← pow_mul]
  have h3 : (2 * C₀) ^ e ≤ Real.exp ((2 * C₀) ^ e * f i) := by
    have hfi := hf i
    have hce : (0 : ℝ) ≤ (2 * C₀) ^ e := by positivity
    have := Real.add_one_le_exp ((2 * C₀) ^ e * f i)
    nlinarith
  calc
    (u i : ℝ) ≤ Real.exp (A * f i) * (1 + b' i) ^ e := bound i
    _ ≤ Real.exp (A * f i) * ((2 * C₀) ^ e * (1 + b i) ^ (d₀ * e)) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
    _ = (Real.exp (A * f i) * (2 * C₀) ^ e) * (1 + b i) ^ (d₀ * e) := by ring
    _ ≤ (Real.exp (A * f i) * Real.exp ((2 * C₀) ^ e * f i)) * (1 + b i) ^ (d₀ * e) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg _)) (by positivity)
    _ = Real.exp ((A + (2 * C₀) ^ e) * f i) * (1 + b i) ^ (d₀ * e) := by
      rw [add_mul, Real.exp_add]

/-! ## 4. Host algorithm `rlweMeteredBits` & uniform compilation -/

set_option maxHeartbeats 2400000 in
private theorem exists_recoveryFinish_outBound :
    ∃ c_out d_out : ℕ,
      ∀ (x : RLWEScalarInput) [NeZero x.conductor],
        3 ≤ x.conductor → x.a₁.length = x.conductor.totient →
        ∀ (h : (toSubexpRecoveryScalarInput x).prepare.isSome = true) (W : ℕ) (bits : BitVec W)
          (z : List ℤ),
          ((Common.said bits : Option PeriodFiltrationRows).bind fun augRows =>
            let res := (toSubexpRecoveryScalarInput x).prepare.get h
            recoveryFinishScalar x.conductor x.modulus x.generators res.1
              (RecoveryScalarInput.coefficients x.conductor.totient x.u₁) res.2.2 augRows) = some z →
          bitSize z < 2 ^ c_out * (leafCount x + W + 1) ^ d_out := by
  let Γ₀ := Ctx.of (RLWEScalarInput × UnaryNumber)
  let Γ₁ := Γ₀.sub fun p => p.1.conductor ≠ 0 ∧ p.1.a₁.length = p.1.conductor.totient
  have (j : Γ₁.ι) : NeZero j.1.1.conductor := ⟨j.2.1⟩
  have hbase : Poly Γ₀ (fun p => p) := ⟨.inp, .sz⟩
  have hx₁ : Poly Γ₁ (fun j => j.1.1) := hbase.fst.weakenSub
  have hm₁ : PolyU Γ₁ (fun j => j.1.1.conductor) :=
    RLWEScalarInput.conductor_poly hx₁ (fun j => j.2.2)
  have hrec₁ : Poly Γ₁ (fun j => toSubexpRecoveryScalarInput j.1.1) :=
    toSubexpRecoveryScalarInput_poly hx₁ hm₁
  have hprep₁ := RecoveryScalarInput.prepare_poly hrec₁ hm₁
  let Γ_post := Γ₁.sub fun j => (toSubexpRecoveryScalarInput j.1.1).prepare.isSome = true
  have hx : Poly Γ_post (fun j => j.1.1.1) := hx₁.weakenSub
  have hW : PolyU Γ_post (fun j => j.1.1.2.n) := hbase.snd.weakenSub.weakenSub
  have hm : PolyU Γ_post (fun j => j.1.1.1.conductor) := hm₁.weakenSub
  have hgot : Poly Γ_post (fun j => (toSubexpRecoveryScalarInput j.1.1.1).prepare.get j.2) :=
    hprep₁.weakenSub.option_get
  have hu := RecoveryScalarInput.coefficients_poly (Poly.un_totient hm)
    hx.snd.snd.snd.snd.snd.fst
  let Δ_post := Γ_post.all (fun j => BitVec j.1.1.2.n)
  have hsaid : Poly Δ_post (fun p => (Common.said p.2.1 : Option PeriodFiltrationRows)) :=
    ProgramTable.poly_said (.list (.list (.list .int))) hW.weaken .var
  have hfin : Poly Δ_post (fun p =>
      (Common.said p.2.1 : Option PeriodFiltrationRows).bind fun augRows =>
        let res := (toSubexpRecoveryScalarInput p.1.1.1.1).prepare.get p.1.2
        recoveryFinishScalar p.1.1.1.1.conductor p.1.1.1.1.modulus p.1.1.1.1.generators res.1
          (RecoveryScalarInput.coefficients p.1.1.1.1.conductor.totient p.1.1.1.1.u₁) res.2.2 augRows) :=
    hsaid.option_bind (recoveryFinishScalar_poly hm.weaken.weaken
      hx.snd.fst.weaken.weaken hx.snd.snd.fst.weaken.weaken
      hgot.fst.weaken.weaken hu.weaken.weaken hgot.snd.snd.weaken.weaken .var)
  have hlist : Poly Δ_post (fun p =>
      ((Common.said p.2.1 : Option PeriodFiltrationRows).bind fun augRows =>
        let res := (toSubexpRecoveryScalarInput p.1.1.1.1).prepare.get p.1.2
        recoveryFinishScalar p.1.1.1.1.conductor p.1.1.1.1.modulus p.1.1.1.1.generators res.1
          (RecoveryScalarInput.coefficients p.1.1.1.1.conductor.totient p.1.1.1.1.u₁) res.2.2 augRows).elim
        ([] : List ℤ) id) :=
    Poly.option_elim hfin (.const []) .var
  obtain ⟨B_out, hB_out, hle⟩ := hlist.un_bitSize.bd.of_ext (Small.bitVec hW.bd)
  obtain ⟨⟨c, d⟩, hbd⟩ := hB_out.exists_lt
  refine ⟨c + d, d, fun x _ _h3 hwidth h W bits z hz => ?_⟩
  let j₁ : Γ₁.ι := ⟨(x, ⟨W⟩), ⟨NeZero.ne _, hwidth⟩⟩
  let j : Γ_post.ι := ⟨j₁, h⟩
  have hstep : bitSize z ≤ B_out j := by
    have h0 := hle j bits trivial
    dsimp only [j, j₁] at h0
    rw [hz] at h0
    exact h0
  have hsz : Γ_post.sz j + 1 = leafCount x + W + 2 := by
    change leafCount (x, UnaryNumber.mk W) + 1 = _
    simp only [leafCount_prod, leafCount_un]
    omega
  have hlt := lt_of_le_of_lt hstep (hbd j)
  rw [hsz] at hlt
  calc
    bitSize z < 2 ^ c * (leafCount x + W + 2) ^ d := hlt
    _ ≤ 2 ^ c * (2 * (leafCount x + W + 1)) ^ d := by
      gcongr; omega
    _ = 2 ^ (c + d) * (leafCount x + W + 1) ^ d := by
      rw [mul_pow, pow_add]; ring

noncomputable def rlweQSize (x : RLWEScalarInput) [NeZero x.conductor] : ℕ :=
  match (toSubexpRecoveryScalarInput x).prepare with
  | none => 0
  | some res => leafCount res.2.2

noncomputable def rlweClocks (a : ClockCoefficients) (e₀ : ℕ × ℕ) (C₀ e : ℕ)
    (x : RLWEScalarInput) [NeZero x.conductor] : InstanceClocks :=
  instanceClocks a e₀ C₀ (wordCs e) (x.conductor.lcm 4).totient (rlweQSize x)

noncomputable def rlweOutWidth (a : ClockCoefficients) (e₀ : ℕ × ℕ) (C₀ e c_out d_out : ℕ)
    (x : RLWEScalarInput) [NeZero x.conductor] : ℕ :=
  2 ^ c_out * (leafCount x + (rlweClocks a e₀ C₀ e x).readWidth + 1) ^ d_out + 1

noncomputable def rlweMeteredBits (a : ClockCoefficients) (e₀ : ℕ × ℕ) (C₀ e c_out d_out : ℕ)
    (F : Tape.Source) (x : RLWEScalarInput) [NeZero x.conductor] : Alg Programs (List Bool) :=
  let clocks := rlweClocks a e₀ C₀ e x
  let W_out := rlweOutWidth a e₀ C₀ e c_out d_out x
  if h : (toSubexpRecoveryScalarInput x).prepare.isSome = true then
    let res := (toSubexpRecoveryScalarInput x).prepare.get h
    (meteredFiltration e₀ e clocks.localClock clocks.readWidth clocks.totalClock clocks.request
      F res.2.2).bind fun r =>
      .pure (match r.bind (fun p =>
        (Common.said p.1 : Option PeriodFiltrationRows).bind (fun augRows =>
          recoveryFinishScalar x.conductor x.modulus x.generators res.1
            (RecoveryScalarInput.coefficients x.conductor.totient x.u₁) res.2.2 augRows)) with
      | some z => if bitSize z < W_out then true :: bitsOf z else List.replicate W_out false
      | none => List.replicate W_out false)
  else
    .pure (List.replicate W_out false)

private theorem poly_lcm_four {Γ : Ctx} {m : Γ.ι → ℕ} (hm : PolyU Γ m) :
    PolyU Γ (fun i => (m i).lcm 4) := by
  have hm' := hm.toPoly
  have h4 : Poly Γ (fun i => m i % 4 = 0) := (hm'.nat_mod (.const 4)).eq (.const 0)
  have h2 : Poly Γ (fun i => m i % 2 = 0) := (hm'.nat_mod (.const 2)).eq (.const 0)
  have hval : Poly Γ (fun i => (m i).lcm 4) :=
    (Poly.ite' h4 hm' (Poly.ite' h2 ((QL.Poly.const 2).nat_mul hm')
      ((QL.Poly.const 4).nat_mul hm'))).congr fun i => by
      rcases eq_or_ne (m i) 0 with h0 | h0
      · simp [h0]
      · by_cases hd4 : m i % 4 = 0
        · simp only [hd4, ↓reduceIte]
          have hdiv : 4 ∣ m i := Nat.dvd_of_mod_eq_zero hd4
          exact (Nat.lcm_eq_left hdiv).symm
        · simp only [hd4, ↓reduceIte]
          by_cases hd2 : m i % 2 = 0
          · simp only [hd2, ↓reduceIte]
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hd2
            have hkodd : k % 2 = 1 := by omega
            have hcop : Nat.Coprime k 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hkodd)
            have : (m i).lcm 4 = 2 * m i := by
              rw [hk, show (4 : ℕ) = 2 * 2 by rfl, Nat.lcm_mul_left, hcop.lcm_eq_mul]
              ring
            exact this.symm
          · simp only [hd2, ↓reduceIte]
            have hcop : Nat.Coprime (m i) 4 := by
              rw [show (4 : ℕ) = 2 ^ 2 by rfl]
              exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_right 2
            rw [hcop.lcm_eq_mul, mul_comm]
  exact PolyU.of_bd hval (((Poly.un_const 4).un_mul hm).bd.of_le fun i => by
    rcases eq_or_ne (m i) 0 with h0 | h0
    · simp [h0]
    · exact Nat.le_of_dvd (by positivity) (Nat.lcm_dvd (dvd_mul_left (m i) 4) (dvd_mul_right 4 (m i))))

private abbrev RLWERaw := { x : RLWEScalarInput // ∃ I : SubexpRLWEOriginalScalar, I.input = x }

private instance (j : RLWERaw) : NeZero j.val.conductor := by
  obtain ⟨I, hI⟩ := j.2
  rw [← hI]
  exact I.nonzero

private theorem rlweRaw_width (j : RLWERaw) : j.val.a₁.length = j.val.conductor.totient := by
  obtain ⟨I, hI⟩ := j.2
  rw [← hI]
  exact I.input_width

private theorem rlweRaw_large (j : RLWERaw) : 3 ≤ j.val.conductor := by
  obtain ⟨I, hI⟩ := j.2
  rw [← hI]
  exact I.large

private theorem rlweRaw_poly (sz : RLWERaw → ℕ) :
    Poly (fed sz (fun _ => 0) (fun j => wordsOf j.val)) (fun p => p.1.val) := by
  let Γ := fed sz (fun _ => 0) (fun j : RLWERaw => wordsOf j.val)
  have input := (poly_fed (sz := sz) (L := fun _ => 0) (input := fun j : RLWERaw => wordsOf j.val)).fst
  have parse : Poly Γ (fun p => BinaryTree.parse (unpack (wordsOf p.1.val))) := input.val_parse
  refine parse.of_enc fun p => ?_
  have code := (gives_wordsOf p.1.val).begins
  rw [Machine.Begins, Machine.inputBits_length] at code
  exact BinaryTree.parse_eq_of_prefix code

set_option maxHeartbeats 4800000 in
private theorem brisk_rlweMeteredBits (a : ClockCoefficients) (e₀ : ℕ × ℕ)
    (C₀ e c_out d_out : ℕ) (F : Tape.Source) :
    let clocks (j : RLWERaw) := rlweClocks a e₀ C₀ e j.val
    let W_out (j : RLWERaw) := rlweOutWidth a e₀ C₀ e c_out d_out j.val
    let sz (j : RLWERaw) :=
      (wordsOf j.val).length + (clocks j).localClock + (clocks j).request +
        (clocks j).readWidth + (clocks j).totalClock + W_out j
    Brisk (fed sz (fun _ => 0) (fun j => wordsOf j.val)) (fun _ => timedProgramAnswers)
      (fun p => rlweMeteredBits a e₀ C₀ e c_out d_out F p.1.val) := by
  intro clocks W_out sz
  let Γ := fed sz (fun _ => 0) (fun j : RLWERaw => wordsOf j.val)
  have hx : Poly Γ (fun p => p.1.val) := rlweRaw_poly sz
  have hm : PolyU Γ (fun p => p.1.val.conductor) :=
    RLWEScalarInput.conductor_poly hx (fun p => rlweRaw_width p.1)
  have hrec := toSubexpRecoveryScalarInput_poly hx hm
  have hprep := RecoveryScalarInput.prepare_poly hrec hm
  have hqSize : Poly Γ (fun p => rlweQSize p.1.val) := by
    have hq0 : Poly Γ (fun p => (toSubexpRecoveryScalarInput p.1.val).prepare.elim 0
        (fun res => leafCount res.2.2)) :=
      Poly.option_elim hprep (.const 0) Poly.var.snd.snd.un_leafCount.toPoly
    exact hq0.congr fun p => by
      unfold rlweQSize
      cases (toSubexpRecoveryScalarInput p.1.val).prepare <;> rfl
  have hamb : PolyU Γ (fun p => (p.1.val.conductor.lcm 4).totient) :=
    Poly.un_totient (poly_lcm_four hm)
  obtain ⟨hB, hR, hW, hN⟩ := instanceClocks_poly a e₀ C₀ (wordCs e) hamb hqSize
  have bdR : PBd Γ (fun p => (clocks p.1).localClock) :=
    PBd.sz.of_le fun p => by change _ ≤ sz p.1 + _; unfold sz; omega
  have bdW : PBd Γ (fun p => (clocks p.1).readWidth) :=
    PBd.sz.of_le fun p => by change _ ≤ sz p.1 + _; unfold sz; omega
  have bdN : PBd Γ (fun p => (clocks p.1).totalClock) :=
    PBd.sz.of_le fun p => by change _ ≤ sz p.1 + _; unfold sz; omega
  have hW_out_poly : Poly Γ (fun p => W_out p.1) :=
    ((QL.Poly.const (2 ^ c_out : ℕ)).nat_mul
      ((hx.un_leafCount.toPoly.nat_add hW).nat_succ.nat_pow (.un_const d_out))).nat_succ
  have hW_out : PolyU Γ (fun p => W_out p.1) :=
    PolyU.of_bd hW_out_poly (PBd.sz.of_le fun p => by change _ ≤ sz p.1 + _; unfold sz; omega)
  have hR_u : PolyU Γ (fun p => (clocks p.1).localClock) := PolyU.of_bd hR bdR
  have hW_u : PolyU Γ (fun p => (clocks p.1).readWidth) := PolyU.of_bd hW bdW
  have hN_u : PolyU Γ (fun p => (clocks p.1).totalClock) := PolyU.of_bd hN bdN
  let Δ := Γ.sub (fun p => (toSubexpRecoveryScalarInput p.1.val).prepare.isSome = true)
  have hpos : Brisk Δ (fun _ => timedProgramAnswers)
      (fun p => rlweMeteredBits a e₀ C₀ e c_out d_out F p.1.1.val) := by
    have hgot : Poly Δ (fun p => (toSubexpRecoveryScalarInput p.1.1.val).prepare.get p.2) :=
      hprep.weakenSub.option_get
    have hB' : Poly Γ (fun p => (clocks p.1).request) := hB
    have hfilt := brisk_meteredFiltration e₀ e F hgot.snd.snd
      hR_u.weakenSub hW_u.weakenSub hN_u.weakenSub hB'.weakenSub
    let P_out (p : Δ.ι) (r : Option (BitVec (clocks p.1.1).readWidth × ℕ)) : Prop :=
      (meteredFiltration e₀ e (clocks p.1.1).localClock (clocks p.1.1).readWidth
        (clocks p.1.1).totalClock (clocks p.1.1).request F
        ((toSubexpRecoveryScalarInput p.1.1.val).prepare.get p.2).2.2).Out timedProgramAnswers r
    let Δ' := Δ.ext (fun p => Option (BitVec (clocks p.1.1).readWidth × ℕ)) P_out
    have hx' := hx.weakenSub.weaken (P := P_out)
    have hm' := hm.weakenSub.weaken (P := P_out)
    have hgot' := hgot.weaken (P := P_out)
    have hW' := hW_u.weakenSub.weaken (P := P_out)
    have hWout' := hW_out.weakenSub.weaken (P := P_out)
    have hu' := RecoveryScalarInput.coefficients_poly (Poly.un_totient hm')
      hx'.snd.snd.snd.snd.snd.fst
    have hdecoded : Poly Δ' (fun p =>
        p.2.1.bind fun q =>
          (Common.said q.1 : Option PeriodFiltrationRows).bind fun augRows =>
            let res := (toSubexpRecoveryScalarInput p.1.1.1.val).prepare.get p.1.2
            recoveryFinishScalar p.1.1.1.val.conductor p.1.1.1.val.modulus
              p.1.1.1.val.generators res.1
              (RecoveryScalarInput.coefficients p.1.1.1.val.conductor.totient p.1.1.1.val.u₁)
              res.2.2 augRows) := by
      refine Poly.var.option_bind ?_
      have hsaid : Poly (Δ'.ext (fun p => BitVec (clocks p.1.1.1).readWidth × ℕ)
          (fun p q => p.2.1 = some q))
          (fun p => (Common.said p.2.1.1 : Option PeriodFiltrationRows)) :=
        ProgramTable.poly_said (.list (.list (.list .int))) hW'.weaken Poly.var.fst
      exact hsaid.option_bind (recoveryFinishScalar_poly hm'.weaken.weaken
        hx'.snd.fst.weaken.weaken hx'.snd.snd.fst.weaken.weaken
        hgot'.fst.weaken.weaken hu'.weaken.weaken hgot'.snd.snd.weaken.weaken Poly.var)
    have hzeros := Poly.list_replicate hWout' (.const false)
    have hWout_poly : Poly Δ' (fun p => W_out p.1.1.1) := PolyU.toPoly hWout'
    let postFn (p : Δ.ι) (r : Option (BitVec (clocks p.1.1).readWidth × ℕ)) : List Bool :=
      match r.bind (fun q =>
        (Common.said q.1 : Option PeriodFiltrationRows).bind fun augRows =>
          let res := (toSubexpRecoveryScalarInput p.1.1.val).prepare.get p.2
          recoveryFinishScalar p.1.1.val.conductor p.1.1.val.modulus
            p.1.1.val.generators res.1
            (RecoveryScalarInput.coefficients p.1.1.val.conductor.totient p.1.1.val.u₁)
            res.2.2 augRows) with
      | some z => if bitSize z < W_out p.1.1 then true :: bitsOf z else List.replicate (W_out p.1.1) false
      | none => List.replicate (W_out p.1.1) false
    have hpost : Poly Δ' (fun p => postFn p.1 p.2.1) :=
      (Poly.option_elim hdecoded hzeros.weakenSub
        (Poly.ite' (Poly.var.un_bitSize.toPoly.nat_lt hWout_poly.weaken)
          ((QL.Poly.const true).cons Poly.var.bitsOf) hzeros.weaken)).congr fun p => by
        dsimp only [postFn]
        cases p.2.1.bind _ <;> rfl
    exact (Feas.bind hfilt (Feas.pure (ans := fun _ => timedProgramAnswers) hpost)).congr fun p => by
      unfold rlweMeteredBits
      rw [dite_eq_left p.2]
  have hneg : Brisk (Γ.sub fun p => ¬ (toSubexpRecoveryScalarInput p.1.val).prepare.isSome = true)
      (fun _ => timedProgramAnswers)
      (fun p => rlweMeteredBits a e₀ C₀ e c_out d_out F p.1.1.val) :=
    (Feas.pure (Poly.list_replicate hW_out.weakenSub (.const false))).congr fun p => by
      unfold rlweMeteredBits
      rw [dite_eq_right p.2]
  exact (Feas.ite hprep.option_isSome.eq_true hpos hneg).congr fun p => by split <;> rfl

open Classical in
private theorem outputWeight_partition' {P : Prog Empty Empty} {ps input} {T W : ℕ}
    (good : BitVec W → Prop) :
    outputWeight P ps T input good + outputWeight P ps T input (¬good ·) =
      outputWeight P ps T input (fun _ : BitVec W => True) := by
  simp only [outputWeight, Prog.haltedPayoff, ← List.sum_map_add]
  exact congrArg _ (List.map_congr_left fun r _ => by by_cases good r.out <;> simp [*])

set_option maxHeartbeats 2800000 in
private theorem rlweMeteredBits_law
    {a : ClockCoefficients} {e₀ : ℕ × ℕ} {C₀ e c_out d_out : ℕ}
    {F : Tape.Source} {A₀ A₁ : Prog Empty Empty} {Aux}
    (formats : Formats e₀ e C₀ A₀ A₁ Aux)
    (packed : ∀ i : CappedInstance 3,
      let n := i.1.origin.conductor.totient
      let size := leafCount i.1.input
      let B := 2 * clockPolynomial a.request size
      let W := 2 * clockPolynomial a.output (size + hostEnvelope a.tower n) + 1
      let T := expectedInterpreterSteps a (wordCs e) n size
      Part3.Samples F.oracle (wordCs e) i.1.input (packedInstanceRun i.1) ⊤
        (dimensionCap a.dimension n) B T ∧
      (packedInstanceRun i.1).Sure (baseAns (2 * wordCs e))
        (fun out => i.1.valid out ∧ bitSize out < W))
    (hout : ∀ (x : RLWEScalarInput) [NeZero x.conductor],
      3 ≤ x.conductor → x.a₁.length = x.conductor.totient →
      ∀ (h : (toSubexpRecoveryScalarInput x).prepare.isSome = true) (W : ℕ) (bits : BitVec W)
        (z : List ℤ),
        ((Common.said bits : Option PeriodFiltrationRows).bind fun augRows =>
          let res := (toSubexpRecoveryScalarInput x).prepare.get h
          recoveryFinishScalar x.conductor x.modulus x.generators res.1
            (RecoveryScalarInput.coefficients x.conductor.totient x.u₁) res.2.2 augRows) = some z →
        bitSize z < 2 ^ c_out * (leafCount x + W + 1) ^ d_out)
    (I : SubexpRLWEOriginalScalar) (iso : I.Isolated) :
    let Wout := rlweOutWidth a e₀ C₀ e c_out d_out I.input
    let L := (programLaws A₀ A₁).fn 0
    let correct := fun out : BitVec Wout => ∃ z, I.Correct z ∧ Says out z
    let allowed := fun out : BitVec Wout => out = 0 ∨ correct out
    let prog := rlweMeteredBits a e₀ C₀ e c_out d_out F I.input
    prog.wp L 0 (badWritten Wout allowed) ≤ 0 ∧
      prog.wp L 0 (badWritten Wout correct) ≤ 1 / 3 := by
  classical
  have hprep_some : (toSubexpRecoveryScalarInput I.input).prepare.isSome = true :=
    I.isolated_prepare_isSome iso
  obtain ⟨w, hw_in, hw_cond⟩ := I.queryInstance hprep_some
  let clocks := rlweClocks a e₀ C₀ e I.input
  let Wout := rlweOutWidth a e₀ C₀ e c_out d_out I.input
  have hqSize_eq : rlweQSize I.input = leafCount w.1.input := by
    unfold rlweQSize
    rw [← Option.some_get hprep_some, hw_in]
  have hamb_eq : (I.input.conductor.lcm 4).totient = w.1.origin.conductor.totient := by
    change (I.m.lcm 4).totient = _
    rw [hw_cond]
  have hclocks_eq : clocks =
      instanceClocks a e₀ C₀ (wordCs e) w.1.origin.conductor.totient (leafCount w.1.input) := by
    unfold clocks rlweClocks
    rw [hqSize_eq, hamb_eq]
  have hpacked := packed w
  let laws := programLaws A₀ A₁
  let host := meteredFiltration e₀ e clocks.localClock clocks.readWidth clocks.totalClock
    clocks.request F w.1.input
  have sample : Part3.Samples F.oracle (wordCs e) w.1.input (packedInstanceRun w.1) ⊤
      (dimensionCap a.dimension w.1.origin.conductor.totient) clocks.request
      (expectedInterpreterSteps a (wordCs e) w.1.origin.conductor.totient (leafCount w.1.input)) := by
    simpa only [hclocks_eq, instanceClocks] using hpacked.1
  have hcap : 2 * needBound e₀ C₀ (dimensionCap a.dimension w.1.origin.conductor.totient)
      clocks.request ≤ clocks.localClock := by
    have : clocks.localClock =
        samplerLocalCap e₀ C₀ (dimensionCap a.dimension w.1.origin.conductor.totient) clocks.request := by
      simp only [hclocks_eq, instanceClocks]
    rw [this]
    exact samplerLocalCap_ge e₀ C₀ _ _
  have hpos : 0 < clocks.localClock := by
    have : clocks.localClock =
        samplerLocalCap e₀ C₀ (dimensionCap a.dimension w.1.origin.conductor.totient) clocks.request := by
      simp only [hclocks_eq, instanceClocks]
    rw [this]
    unfold samplerLocalCap
    omega
  have htime : 3 * ((3 + 3 * clocks.localClock) *
      expectedInterpreterSteps a (wordCs e) w.1.origin.conductor.totient (leafCount w.1.input)) ≤
      clocks.totalClock := by
    simp only [hclocks_eq, instanceClocks]
    exact le_rfl
  have hout_w : (packedInstanceRun w.1).Sure (baseAns (2 * wordCs e))
      (fun y => w.1.valid y ∧ bitSize y < clocks.readWidth) := by
    simpa only [hclocks_eq, instanceClocks] using hpacked.2
  have sure : host.Sure laws.ans (fun r => ∀ p ∈ r, ∃ y, w.1.valid y ∧ Says p.1 y) :=
    (meteredFiltration_sure_short sample laws.ans).mono fun _ yes r hr => by
      obtain ⟨y, tr, write⟩ := yes r hr
      exact ⟨y, (hout_w y tr).1, write (hout_w y tr).2⟩
  have failure : host.prob laws (· = none) ≤ 1 / 3 := by
    have mean := meteredFiltration_mean (W := clocks.readWidth) (N := clocks.totalClock)
      sample formats le_rfl hcap hpos
    refine (prob_le_div (c := clocks.totalClock + 1) clocks.totalClock.succ_pos
      (f := Machine.spent 1 clocks.totalClock 0) ?_).trans
      (ENNReal.div_le_of_le_mul (mean.trans ?_))
    · rintro _ _ rfl
      simp [Machine.spent]
    · rw [mul_comm (1 / 3 : ℝ≥0∞), mul_one_div, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      exact_mod_cast (show ((3 + 3 * clocks.localClock) *
        expectedInterpreterSteps a (wordCs e) w.1.origin.conductor.totient (leafCount w.1.input)) * 3 ≤
        clocks.totalClock + 1 by omega)
  let correct := fun out : BitVec Wout => ∃ z, I.Correct z ∧ Says out z
  let allowed := fun out : BitVec Wout => out = 0 ∨ correct out
  have zeros : List.replicate Wout false = bitList (0 : BitVec Wout) := by
    apply List.ext_getElem
    · simp
    · simp [bitList]
  have post_eq : rlweMeteredBits a e₀ C₀ e c_out d_out F I.input = host.bind fun r =>
      .pure (match r.bind (fun p =>
        (Common.said p.1 : Option PeriodFiltrationRows).bind (fun augRows =>
          let res := (toSubexpRecoveryScalarInput I.input).prepare.get hprep_some
          recoveryFinishScalar I.m I.q I.input.generators res.1
            (RecoveryScalarInput.coefficients I.m.totient I.input.u₁) res.2.2 augRows)) with
      | some z => if bitSize z < Wout then true :: bitsOf z else List.replicate Wout false
      | none => List.replicate Wout false) := by
    unfold rlweMeteredBits
    rw [dite_eq_left hprep_some]
    dsimp only [host, clocks, Wout]
    rw [← hw_in]
    rfl
  have on_some : ∀ p, (some p) ∈ {r | host.Out laws.ans r} →
      ∃ z_out,
        ((some p).bind (fun q =>
          (Common.said q.1 : Option PeriodFiltrationRows).bind (fun augRows =>
            let res := (toSubexpRecoveryScalarInput I.input).prepare.get hprep_some
            recoveryFinishScalar I.m I.q I.input.generators res.1
              (RecoveryScalarInput.coefficients I.m.totient I.input.u₁) res.2.2 augRows)) = some z_out) ∧
        bitSize z_out < Wout ∧ I.Correct z_out := by
    intro p seen
    obtain ⟨y, hy_valid, hy_says⟩ := sure (some p) seen p rfl
    have hsaid : (Common.said p.1 : Option PeriodFiltrationRows) = some y :=
      Common.said_eq_some.2 hy_says
    obtain ⟨z_out, hz_fin, hz_corr⟩ := I.exactOutput iso hprep_some y (fun w' hw' =>
      hy_valid w' (hw'.trans hw_in.symm))
    have hfit : bitSize z_out < Wout := by
      have hlt := hout I.input I.large I.input_width hprep_some clocks.readWidth p.1 z_out (by
        simp only [hsaid, Option.bind_some]
        exact hz_fin)
      exact lt_trans hlt (Nat.lt_succ_self _)
    exact ⟨z_out, by simp only [Option.bind_some, hsaid, hz_fin], hfit, hz_corr⟩
  rw [post_eq]
  simp only [wp_bind]
  constructor
  · refine (wp_mono (laws.good 0) (g := fun _ => 0) ?_).trans wp_zero.le
    rintro (_ | p) seen
    · rw [wp_pure]
      change badWritten Wout allowed (List.replicate Wout false) ≤ 0
      rw [zeros, badWritten_bitList, ite_eq_left (Or.inl rfl)]
    · rw [wp_pure]
      obtain ⟨z_out, hbind, hfit, hz_corr⟩ := on_some p seen
      simp only [hbind, hfit, ↓reduceIte]
      rw [badWritten_true_bitsOf hfit (fun r hr => Or.inr ⟨z_out, hz_corr, hr⟩)]
  · refine (wp_mono (laws.good 0)
      (g := fun r => @ite ℝ≥0∞ (r = none) (Classical.propDecidable _) 1 0) ?_).trans failure
    rintro (_ | p) seen
    · rw [wp_pure]
      change badWritten Wout correct (List.replicate Wout false) ≤ _
      rw [zeros, badWritten_bitList]
      split <;> simp
    · rw [wp_pure]
      obtain ⟨z_out, hbind, hfit, hz_corr⟩ := on_some p seen
      simp only [hbind, hfit, ↓reduceIte]
      rw [badWritten_true_bitsOf hfit (fun r hr => ⟨z_out, hz_corr, hr⟩)]
      simp

set_option maxHeartbeats 3200000 in
private theorem exists_rlweHosted
    {a : ClockCoefficients} {e₀ : ℕ × ℕ} {C₀ e c_out d_out : ℕ}
    {F : Tape.Source} {A₀ A₁ : Prog Empty Empty} {Aux}
    (formats : Formats e₀ e C₀ A₀ A₁ Aux)
    (packed : ∀ i : CappedInstance 3,
      let n := i.1.origin.conductor.totient
      let size := leafCount i.1.input
      let B := 2 * clockPolynomial a.request size
      let W := 2 * clockPolynomial a.output (size + hostEnvelope a.tower n) + 1
      let T := expectedInterpreterSteps a (wordCs e) n size
      Part3.Samples F.oracle (wordCs e) i.1.input (packedInstanceRun i.1) ⊤
        (dimensionCap a.dimension n) B T ∧
      (packedInstanceRun i.1).Sure (baseAns (2 * wordCs e))
        (fun out => i.1.valid out ∧ bitSize out < W))
    (hout : ∀ (x : RLWEScalarInput) [NeZero x.conductor],
      3 ≤ x.conductor → x.a₁.length = x.conductor.totient →
      ∀ (h : (toSubexpRecoveryScalarInput x).prepare.isSome = true) (W : ℕ) (bits : BitVec W)
        (z : List ℤ),
        ((Common.said bits : Option PeriodFiltrationRows).bind fun augRows =>
          let res := (toSubexpRecoveryScalarInput x).prepare.get h
          recoveryFinishScalar x.conductor x.modulus x.generators res.1
            (RecoveryScalarInput.coefficients x.conductor.totient x.u₁) res.2.2 augRows) = some z →
        bitSize z < 2 ^ c_out * (leafCount x + W + 1) ^ d_out) :
    let clocks (j : RLWERaw) := rlweClocks a e₀ C₀ e j.val
    let Wout (j : RLWERaw) := rlweOutWidth a e₀ C₀ e c_out d_out j.val
    let sz (j : RLWERaw) :=
      (wordsOf j.val).length + (clocks j).localClock + (clocks j).request +
        (clocks j).readWidth + (clocks j).totalClock + Wout j
    ∃ (P : Prog Empty Empty) (Cg : ℕ × ℕ) (K z U : RLWERaw → ℕ),
      PBd (bare sz) z ∧ PBd (bare sz) U ∧
      PBd (bare fun j : RLWERaw => (clocks j).localClock + (clocks j).request + 1) K ∧
      ∀ (I : SubexpRLWEOriginalScalar),
        let j : RLWERaw := ⟨I.input, I, rfl⟩
        let Q := budgetTime Cg 1 1 (K j)
        let steps := P.length + ([(wordsOf I.input).length].map Prog.wt).sum +
          (z j + (z j + 30 * Q + 1) * U j + Wout j) + 1
        QubitsOn P [(wordsOf I.input).length] (wordsOf I.input) Q ∧
        HaltsOn P [(wordsOf I.input).length] (wordsOf I.input) steps ∧
        (I.Isolated →
          outputWeight P [(wordsOf I.input).length] steps (wordsOf I.input)
            (fun out : BitVec (Wout j) => out = 0 ∨ ∃ z, I.Correct z ∧ Says out z) = 1 ∧
          (2 : ℝ) / 3 ≤ outputWeight P [(wordsOf I.input).length] steps (wordsOf I.input)
            (fun out : BitVec (Wout j) => ∃ z, I.Correct z ∧ Says out z)) := by
  intro clocks Wout sz
  obtain ⟨t₀, run₀⟩ := exists_runner A₀
  obtain ⟨t₁, run₁⟩ := exists_runner A₁
  obtain ⟨u, coins⟩ := exists_coins
  obtain ⟨s, Cg, level, runs⟩ := samplerGuestText_machine run₀ run₁ coins
  obtain ⟨c_w, d_w, width_unif⟩ := meteredWidth_uniform e₀ Cg e
  let text (j : RLWERaw) := rlweMeteredBits a e₀ C₀ e c_out d_out F j.val
  let K (j : RLWERaw) := 2 ^ c_w * ((clocks j).localClock + (clocks j).request + 3) ^ d_w
  have hK : PBd (bare fun j : RLWERaw => (clocks j).localClock + (clocks j).request + 1) K :=
    (PBd.const (2 ^ c_w)).mul ((PBd.sz.add (.const 2)).pow d_w)
  have asks (j : RLWERaw) : (text j).Asks timedProgramAnswers fun q =>
      (wordsOf (samplerDial Cg q).1).length ≤ K j := by
    unfold text rlweMeteredBits
    split_ifs with h
    · exact (width_unif (clocks j).localClock (clocks j).request F _
        (clocks j).readWidth (clocks j).totalClock).bind fun _ _ => .pure
    · exact .pure
  have hin : PBd (bare sz) (fun j : RLWERaw => (wordsOf j.val).length) :=
    PBd.sz.of_le fun j => by change _ ≤ sz j; unfold sz; omega
  have compiled := brisk_rlweMeteredBits a e₀ C₀ e c_out d_out F
  obtain ⟨J, hJ, events⟩ := compiled.events
  obtain ⟨U, hU, dom⟩ := hJ.of_ext (small_fed hin (PBd.const 0))
  have fast (j : RLWERaw) : (text j).events (.on timedProgramAnswers) ≤ U j :=
    (events ⟨j, (unpack (wordsOf j.val), ⟨0⟩), rfl⟩).trans (Nat.cast_le.2 (dom j _ rfl))
  have code := compiled.subst (feas_samplerDispatch Cg)
    (fun _ q _ => samplerDispatch_sure Cg q) (by intro _ _; trivial)
  have size (j : RLWERaw) q
      (posed : ((text j).subst (samplerDispatch Cg)).Asked samplerCallAnswers q) :
      (wordsOf q.1).length ≤ K j := by
    obtain ⟨q', asked, call⟩ := asked_subst posed
    exact samplerDispatch_asks Cg q' q call ▸
      asks j q' (asked.mono fun r a => samplerDispatch_sure Cg r a)
  obtain ⟨P, z, hz, drive⟩ := exists_hostedSampler runs code.feas hin size
  refine ⟨P, Cg, K, z, U, hz, hU, hK, fun I => ?_⟩
  let j : RLWERaw := ⟨I.input, I, rfl⟩
  let Q := budgetTime Cg 1 1 (K j)
  let steps := P.length + ([(wordsOf I.input).length].map Prog.wt).sum +
    (z j + (z j + 30 * Q + 1) * U j + Wout j) + 1
  have tall := drive j ℕ (tall noOracle Q) 0 (fun _ _ => 0) 0 (level_tall (N := Q)).good
  simp only [mul_zero, zero_mul, zero_add, Fn.price_zero] at tall
  have tallBound := meteredHost_tall runs (asks j)
  have space : QubitsOn P [(wordsOf I.input).length] (wordsOf I.input) Q :=
    pricedQubits (tall.mono tallBound) ENNReal.zero_lt_top
  have worst := drive j Unit (worst noOracle) 1 (fun _ _ => 0) () good_worst
  simp only [mul_one, one_mul] at worst
  have timeBoundHost := meteredHost_worst (s := s) (C := Cg) (z := z j) (fast j) (asks j)
  have halt : HaltsOn P [(wordsOf I.input).length] (wordsOf I.input) steps :=
    pricedHalts (T := z j + (z j + 30 * Q + 1) * U j + Wout j) (worst.mono (by
      have h1 : ((z j : ℝ≥0∞) + (((z j + 30 * Q + 1) * U j : ℕ) : ℝ≥0∞)) ≤
          ((z j + (z j + 30 * Q + 1) * U j + Wout j : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (by omega : z j + (z j + 30 * Q + 1) * U j ≤
          z j + (z j + 30 * Q + 1) * U j + Wout j)
      exact (add_le_add le_rfl timeBoundHost).trans h1))
  refine ⟨space, halt, fun iso => ?_⟩
  have hlaw := rlweMeteredBits_law formats packed hout I iso
  have htext_eq : text j = rlweMeteredBits a e₀ C₀ e c_out d_out F I.input := by
    unfold text
    congr 1
  have hWout_eq : Wout j = rlweOutWidth a e₀ C₀ e c_out d_out I.input := by
    unfold Wout
    congr 1
  let correct := fun out : BitVec (Wout j) => ∃ z, I.Correct z ∧ Says out z
  let allowed := fun out : BitVec (Wout j) => out = 0 ∨ correct out
  have check (P' : BitVec (Wout j) → Prop) (ε : ℝ≥0∞)
      (le : (text j).wp ((programLaws A₀ A₁).fn 0) 0 (badWritten (Wout j) P') ≤ ε) :
      ENNReal.ofReal (outputWeight P [(wordsOf I.input).length]
        steps (wordsOf I.input) (fun r => ¬P' r)) ≤ ε := by
    have valued := drive j (Seen Arity.empty) (drawn emptyLaw) 0
      (fun l _ => badWritten (Wout j) P' l) (Seen.start _ 0) good_drawn
    simp only [mul_zero, zero_mul, zero_add, Fn.price_zero] at valued
    exact badWritten_ofHalts
      (valued.mono ((meteredHost_drawn (K := K j) run₀ run₁ coins runs _).trans le))
  have sound := check allowed 0 (by simpa only [htext_eq, hWout_eq] using hlaw.1)
  have success := check correct (1 / 3) (by simpa only [htext_eq, hWout_eq] using hlaw.2)
  constructor
  · have no : outputWeight P [(wordsOf I.input).length] steps (wordsOf I.input) (fun r => ¬allowed r) = 0 :=
      ENNReal.ofReal_eq_zero.1 (le_zero_iff.1 sound) |>.antisymm (outputWeight_nonneg _)
    have one := (outputWeight_setWidth (m := 0) (N := Wout j) (Nat.zero_le _) (fun _ => True)).symm.trans
      (haltingOutputEnds halt)
    linarith [outputWeight_partition' (P := P) (ps := [(wordsOf I.input).length])
      (input := wordsOf I.input) (T := steps) allowed, one]
  · have fail := ENNReal.toReal_mono (by simp : (1 / 3 : ℝ≥0∞) ≠ ⊤) success
    rw [ENNReal.toReal_ofReal (outputWeight_nonneg _)] at fail
    norm_num [ENNReal.toReal_div] at fail
    have one := (outputWeight_setWidth (m := 0) (N := Wout j) (Nat.zero_le _) (fun _ => True)).symm.trans
      (haltingOutputEnds halt)
    linarith [outputWeight_partition' (P := P) (ps := [(wordsOf I.input).length])
      (input := wordsOf I.input) (T := steps) correct, one]

set_option maxHeartbeats 3600000 in
/-- Uniform quantum recovery program for subexponential Theorem 1 with
separate worst-case running time `exp (C * sqrt (n * log (2 * n))) * (1 + B) ^ E`
and simultaneous qubit count `exp (C * log (2 * n) ^ 2) * (1 + B) ^ E`,
zero-error soundness, and success probability at least `2 / 3` on every
isolated instance. -/
theorem subexpRLWE_instance_recovery :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (I : SubexpRLWEOriginalScalar),
      let κ := (wordsOf I.input).length
      let n : ℝ := I.m.totient
      let B : ℝ := bitSize I.input
      let timeBound := Real.exp (C * Real.sqrt (n * Real.log (2 * n))) * (1 + B) ^ E
      let qubitBound := Real.exp (C * Real.log (2 * n) ^ 2) * (1 + B) ^ E
      QubitsOn P [κ] (wordsOf I.input) qubitBound ∧
      ∃ T W : ℕ, (T : ℝ) ≤ timeBound ∧ W ≤ T ∧ HaltsOn P [κ] (wordsOf I.input) T ∧
        (I.Isolated →
          outputWeight P [κ] T (wordsOf I.input)
            (fun out : BitVec W => out = 0 ∨ ∃ z, I.Correct z ∧ Says out z) = 1 ∧
          (2 : ℝ) / 3 ≤ outputWeight P [κ] T (wordsOf I.input)
            (fun out : BitVec W => ∃ z, I.Correct z ∧ Says out z)) := by
  classical
  obtain ⟨P₀, P₁, C₀, ePrep, e, _, hyp⟩ := IntLat.hyp_sampler
  let e₀ := (0, ePrep)
  obtain ⟨Aux, formats⟩ := exists_formats hyp
  obtain ⟨a, F, packed⟩ := exists_instanceClocks 3 (wordCs e)
  obtain ⟨c_out, d_out, hout⟩ := exists_recoveryFinish_outBound
  let clocks (j : RLWERaw) := rlweClocks a e₀ C₀ e j.val
  let R (j : RLWERaw) := (clocks j).localClock
  let Breq (j : RLWERaw) := (clocks j).request
  let Wread (j : RLWERaw) := (clocks j).readWidth
  let N (j : RLWERaw) := (clocks j).totalClock
  let Wout (j : RLWERaw) := rlweOutWidth a e₀ C₀ e c_out d_out j.val
  let sz (j : RLWERaw) := (wordsOf j.val).length + R j + Breq j + Wread j + N j + Wout j
  obtain ⟨P, Cg, K, z, U, hz, hU, hK, physical⟩ := exists_rlweHosted formats packed hout
  -- Polynomial bound on `rlweQSize` in terms of `bitSize j.val`
  have qSize_pbd : ∃ C₁ : ℝ, ∃ d₁ : ℕ, 1 ≤ C₁ ∧
      ∀ j : RLWERaw, (rlweQSize j.val : ℝ) ≤ C₁ * (1 + (bitSize j.val : ℝ)) ^ d₁ := by
    let Γ_raw := (Ctx.of RLWEScalarInput).sub (fun x => ∃ I : SubexpRLWEOriginalScalar, I.input = x)
    have hx_raw : Poly Γ_raw (fun j => j.val) :=
      Poly.weakenSub (⟨.inp, .sz⟩ : Poly (Ctx.of RLWEScalarInput) id)
    have hm_raw : PolyU Γ_raw (fun j => j.val.conductor) :=
      RLWEScalarInput.conductor_poly hx_raw rlweRaw_width
    have hrec_raw := toSubexpRecoveryScalarInput_poly hx_raw hm_raw
    have hprep_raw := RecoveryScalarInput.prepare_poly hrec_raw hm_raw
    have hq_bd : PBd Γ_raw (fun j => rlweQSize j.val) := by
      have hp : Poly Γ_raw (fun j =>
          match (toSubexpRecoveryScalarInput j.val).prepare with
          | none => ([] : List ℕ)
          | some res => List.replicate (leafCount res.2.2) 0) :=
        (Poly.option_elim hprep_raw (.const [])
          (Poly.list_replicate Poly.var.snd.snd.un_leafCount (.const 0))).congr fun j => by
          cases (toSubexpRecoveryScalarInput j.val).prepare <;> rfl
      exact hp.un_length.bd.of_le fun j => by
        unfold rlweQSize
        cases (toSubexpRecoveryScalarInput j.val).prepare <;> simp
    obtain ⟨⟨cq, dq⟩, hq_lt⟩ := hq_bd.exists_lt
    refine ⟨(2 ^ cq : ℕ), dq, by exact_mod_cast Nat.one_le_two_pow, fun j => ?_⟩
    have hle : rlweQSize j.val ≤ 2 ^ cq * (bitSize j.val + 1) ^ dq := by
      refine (hq_lt j).le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
      exact Nat.add_le_add_right (leafCount_le_length_bitsOf j.val) 1
    have hleR : (rlweQSize j.val : ℝ) ≤ (2 ^ cq : ℕ) * (1 + (bitSize j.val : ℝ)) ^ dq := by
      have : ((2 ^ cq * (bitSize j.val + 1) ^ dq : ℕ) : ℝ) =
          (2 ^ cq : ℕ) * (1 + (bitSize j.val : ℝ)) ^ dq := by push_cast; ring
      rw [← this]
      exact_mod_cast hle
    exact hleR
  obtain ⟨C₁, d₁, hC₁, hqSize_le⟩ := qSize_pbd
  -- Resource growth analysis
  let ambient (j : RLWERaw) := (j.val.conductor.lcm 4).totient
  let orig (j : RLWERaw) := j.val.conductor.totient
  let x (j : RLWERaw) := Real.sqrt ((ambient j : ℝ) * Real.log (2 * (ambient j : ℝ)))
  let y (j : RLWERaw) := Real.log (2 * (ambient j : ℝ)) ^ 2
  let b (j : RLWERaw) : ℝ := bitSize j.val
  let b' (j : RLWERaw) : ℝ := max (bitSize j.val : ℝ) (rlweQSize j.val : ℝ)
  have degree (j : RLWERaw) : 2 ≤ ambient j := by
    have h3 : 3 ≤ j.val.conductor.lcm 4 := by
      have := rlweRaw_large j
      have hpos : 0 < j.val.conductor.lcm 4 := Nat.lcm_pos (by omega) (by decide)
      exact le_trans this (Nat.le_of_dvd hpos (Nat.dvd_lcm_left _ _))
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
      (even_iff_two_dvd.mp (Nat.totient_even (by omega)))
  have nonneg_b (j : RLWERaw) : 0 ≤ b j := Nat.cast_nonneg _
  have nonneg_b' (j : RLWERaw) : 0 ≤ b' j := le_max_of_le_left (Nat.cast_nonneg _)
  have b'_poly (j : RLWERaw) : b' j ≤ C₁ * (1 + b j) ^ (max d₁ 1) := by
    have hbi : 0 ≤ b j := nonneg_b j
    have h1 : (1 + b j) ^ 1 ≤ (1 + b j) ^ (max d₁ 1) :=
      pow_le_pow_right₀ (by linarith) (le_max_right _ _)
    have h2 : (1 + b j) ^ d₁ ≤ (1 + b j) ^ (max d₁ 1) :=
      pow_le_pow_right₀ (by linarith) (le_max_left _ _)
    apply max_le
    · have : b j ≤ 1 * (1 + b j) ^ 1 := by linarith
      calc b j ≤ 1 * (1 + b j) ^ 1 := this
        _ ≤ C₁ * (1 + b j) ^ (max d₁ 1) :=
          mul_le_mul hC₁ h1 (by positivity) (by linarith)
    · calc (rlweQSize j.val : ℝ) ≤ C₁ * (1 + b j) ^ d₁ := hqSize_le j
        _ ≤ C₁ * (1 + b j) ^ (max d₁ 1) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
  have written_q (j : RLWERaw) : (rlweQSize j.val : ℝ) ≤ b' j := le_max_right _ _
  have hx (j : RLWERaw) : 1 ≤ x j := (degreeExponents (degree j)).2.1
  have hy (j : RLWERaw) : 1 ≤ y j := (degreeExponents (degree j)).1
  have ratio (j : RLWERaw) : y j ≤ 8 * x j := (degreeExponents (degree j)).2.2
  obtain ⟨growthR, growthB⟩ := localClock_growth degree nonneg_b' written_q a e₀ C₀ (wordCs e)
  obtain ⟨growthW, growthN⟩ := totalClock_growth degree nonneg_b' written_q a e₀ C₀ (wordCs e)
  have kGrowth : ResourceGrowth y b' K :=
    pbd hK hy nonneg_b' (add hy nonneg_b' (add hy nonneg_b' growthR growthB) (const hy 1))
  let Q (j : RLWERaw) := budgetTime Cg 1 1 (K j)
  have qGrowth' : ResourceGrowth y b' Q :=
    mul (const hy (budget 1 1 ^ Cg.1)) (pow (mul (const hy 64) kGrowth) Cg.2)
  have qTime' : ResourceGrowth x b' Q :=
    qGrowth'.changeExponent (by norm_num : (0 : ℝ) ≤ 8) nonneg_b' ratio
  have rawGrowth' : ResourceGrowth x b' (fun j => (wordsOf j.val).length) :=
    length _ (fun j => (Nat.cast_le.2 (length_wordsOf_le_bitSize j.val)).trans (le_max_left _ _))
  have leafGrowth' : ResourceGrowth x b' (fun j => leafCount j.val) :=
    length _ (fun j => (Nat.cast_le.2 (leafCount_le_length_bitsOf j.val)).trans (le_max_left _ _))
  have wOutGrowth' : ResourceGrowth x b' Wout :=
    add hx nonneg_b' (mul (const hx (2 ^ c_out))
      (pow (add hx nonneg_b' (add hx nonneg_b' leafGrowth' growthW) (const hx 1)) d_out)) (const hx 1)
  have sized' : ResourceGrowth x b' sz :=
    add hx nonneg_b' (add hx nonneg_b' (add hx nonneg_b' (add hx nonneg_b' (add hx nonneg_b' rawGrowth'
      (growthR.changeExponent (by norm_num : (0 : ℝ) ≤ 8) nonneg_b' ratio))
      (growthB.changeExponent (by norm_num : (0 : ℝ) ≤ 8) nonneg_b' ratio)) growthW) growthN) wOutGrowth'
  have Z' := pbd hz hx nonneg_b' sized'
  have E' := pbd hU hx nonneg_b' sized'
  let steps (j : RLWERaw) :=
    P.length + ([(wordsOf j.val).length].map Prog.wt).sum +
      (z j + (z j + 30 * Q j + 1) * U j + Wout j) + 1
  have spent' : ResourceGrowth x b' steps := by
    have init : ResourceGrowth x b' (fun j => ([(wordsOf j.val).length].map Prog.wt).sum) :=
      (add hx nonneg_b' rawGrowth' (const hx 1)).mono fun j => by
        simpa using Prog.wt_le_succ (wordsOf j.val).length
    exact add hx nonneg_b' (add hx nonneg_b' (add hx nonneg_b' (const hx P.length) init)
      (add hx nonneg_b' (add hx nonneg_b' Z'
        (mul (add hx nonneg_b' (add hx nonneg_b' Z' (mul (const hx 30) qTime')) (const hx 1)) E'))
        wOutGrowth')) (const hx 1)
  have spent_b : ResourceGrowth x b steps :=
    spent'.comp_poly hx nonneg_b nonneg_b' hC₁ b'_poly
  have qGrowth_b : ResourceGrowth y b Q :=
    qGrowth'.comp_poly hy nonneg_b nonneg_b' hC₁ b'_poly
  have base (j : RLWERaw) : 2 ≤ orig j := by
    have h := rlweRaw_large j
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
      (even_iff_two_dvd.mp (Nat.totient_even (by omega)))
  have doubled (j : RLWERaw) : ambient j ≤ 2 * orig j :=
    hermitian_ambient_degree j.val.conductor
  let x₀ (j : RLWERaw) := Real.sqrt ((orig j : ℝ) * Real.log (2 * (orig j : ℝ)))
  let y₀ (j : RLWERaw) := Real.log (2 * (orig j : ℝ)) ^ 2
  have scale (j : RLWERaw) : x j ≤ 2 * x₀ j ∧ y j ≤ 4 * y₀ j :=
    enlarged_ambient_exponents (by exact_mod_cast base j)
      (by exact_mod_cast (show 1 ≤ ambient j from (by decide : 1 ≤ 2).trans (degree j)))
      (by exact_mod_cast doubled j)
  obtain ⟨aT, dT, hT, ht⟩ :=
    spent_b.changeExponent (by norm_num : (0 : ℝ) ≤ 2) nonneg_b fun j => (scale j).1
  obtain ⟨aQ, dQ, hQ, hq⟩ :=
    qGrowth_b.changeExponent (by norm_num : (0 : ℝ) ≤ 4) nonneg_b fun j => (scale j).2
  refine ⟨P, max dT dQ, 1 + max aT aQ, by linarith [le_max_left aT aQ], fun I => ?_⟩
  let j : RLWERaw := ⟨I.input, I, rfl⟩
  have pos : 0 ≤ b j := nonneg_b j
  have grow {m d : ℕ} {M c : ℝ} (hc : 0 ≤ c) (le : (m : ℝ) ≤ Real.exp (M * c) * (1 + b j) ^ d)
      (hm : M ≤ 1 + max aT aQ) (hd : d ≤ max dT dQ) :
      (m : ℝ) ≤ Real.exp ((1 + max aT aQ) * c) * (1 + b j) ^ (max dT dQ) :=
    le.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm hc))
      (pow_le_pow_right₀ (by linarith) hd) (by positivity) (by positivity))
  obtain ⟨space, halt, isolated⟩ := physical I
  refine ⟨space.mono (grow (sq_nonneg _) (hq j)
      (le_max_right .. |>.trans (by linarith)) (le_max_right ..)),
    steps j, Wout j,
    grow (Real.sqrt_nonneg _) (ht j) (le_max_left .. |>.trans (by linarith)) (le_max_left ..),
    by dsimp only [steps]; omega, halt, isolated⟩

end SubexponentialFiltration
