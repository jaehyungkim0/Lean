import PrimeFiltration.SmoothTotientTheorem
import PrimeFiltration.RecoveryCertificate
import PrimeFiltration.RecoveryCongruences

namespace PrimeFiltration

open QL QL.P01 Crypto NumberField Module Matrix

local notation "Rows" => List (List (List ℤ))

/-- A promised written query for the filtration solver. -/
structure RecoveryQuery {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] (generators : List (ZMod m)ˣ) (k : ℕ) where
  rank : ℕ
  positive : 1 ≤ rank
  rank_le : rank ≤ k
  dimension : ℕ
  lattice : HermitianLattice (cyclotomicFixedField K generators) (Fin rank) ℂ
  basis : Basis (Fin dimension) ℤ (lattice.carrierModule.restrictScalars ℤ)
  gram : Matrix (Fin rank) (Fin rank) (cyclotomicFixedField K generators)
  full : lattice.rank = rank
  gram_eq : ∀ v, lattice.metric.gram v = gram.map v

namespace RecoveryQuery

variable {m k : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K] {generators : List (ZMod m)ˣ}

noncomputable def input (q : RecoveryQuery (K := K) generators k) {ζ : K}
    (root : IsPrimitiveRoot ζ m) : SmoothTotientInput :=
  smoothTotientInput root generators q.lattice q.basis q.gram

def exactRows (q : RecoveryQuery (K := K) generators k) : Rows → Prop :=
  IsFiltrationInBasis q.lattice q.basis

/-- A written filtration query for the actual public congruence lattice. -/
noncomputable def ofGraph {q d t r : ℕ} (hq : q ≠ 0) (positive : 1 ≤ r) (cap : r ≤ k)
    (A : Matrix (Fin t) (Fin d) (PrimeResidue (cyclotomicFixedField K generators) q))
    (B : Matrix (Fin t) (Fin d) (𝓞 (cyclotomicFixedField K generators)))
    (lift : B.map (primeReduce (cyclotomicFixedField K generators) q) = A)
    (e : Fin r ≃ Fin d ⊕ Fin t)
    (metric : Metric (cyclotomicFixedField K generators) (Fin r) ℂ)
    (G : Matrix (Fin r) (Fin r) (cyclotomicFixedField K generators))
    (gram_eq : ∀ v, metric.gram v = G.map v) : RecoveryQuery (K := K) generators k := by
  let X := recoveryGraphLattice A e metric
  have : X.Full := recoveryGraphLattice_full A e metric hq
  exact ⟨r, positive, cap, _, X, recoveryGraphBasis A B lift e metric hq, G, X.rk_fin, gram_eq⟩

end RecoveryQuery

section Trials

variable {m k : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K] {generators : List (ZMod m)ˣ}

open OneField

abbrev RecoveryPoint (query : RecoveryQuery (K := K) generators k) :=
  Fin query.rank → cyclotomicFixedField K generators

open scoped IsMulCommutative in
/-- Complex conjugation on any cyclotomic subfield is represented by a
single field automorphism at all of its embeddings. -/
theorem recoverySubfield_conj :
    ∃ c : cyclotomicFixedField K generators →+* cyclotomicFixedField K generators,
      ∀ (v : cyclotomicFixedField K generators →+* ℂ) x, v (c x) = star (v x) := by
  classical
  let F := cyclotomicFixedField K generators
  have := IsCyclotomicExtension.isAbelianGalois {m} ℚ K
  have : IsAbelianGalois ℚ F := inferInstanceAs
    (IsAbelianGalois ℚ (cyclotomicFixedField K generators))
  let φ : F →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    φ (ComplexEmbedding.conjugate φ) (by ext; simp)
  have hConj : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  refine ⟨σ.symm.toRingHom, fun v x => ?_⟩
  obtain ⟨ν, rfl⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ v (by ext; simp)
  have hAll : ComplexEmbedding.IsConj (φ.comp ν.symm) σ.symm := by
    rw [show σ.symm = ν.symm⁻¹ * σ.symm * ν.symm by simp]
    exact hConj.comp _
  exact hAll.eq x

/-- The two written lattice queries and the fixed-instance promises in Theorem 1.
The separation and support comparisons use unit-covolume lengths. -/
structure CertifiedRecoveryInstance (generators : List (ZMod m)ˣ) (k : ℕ) where
  homogeneous : RecoveryQuery (K := K) generators k
  augmented : RecoveryQuery (K := K) generators k
  coordinate : Fin augmented.rank
  planted : RecoveryPoint augmented
  normalForm : Prop
  weight : ℝ
  weight_pos : 0 < weight
  isolated : normalForm →
    Real.exp (-augmented.lattice.metric.submoduleSlope
      (Submodule.span (𝓞 (cyclotomicFixedField K generators)) {planted})) ^ 2 / weight <
        recoveryDeterminant homogeneous.lattice →
    let W := augmented.lattice.degree.term 1
    planted ∈ W.val ∧ planted coordinate = 1 ∧
      ∀ y ∈ W.val, y coordinate = 1 → y = planted

namespace CertifiedRecoveryInstance

variable (I : CertifiedRecoveryInstance (K := K) generators k)

noncomputable def plantedRatio : ℝ :=
  Real.exp (-I.augmented.lattice.metric.submoduleSlope
    (Submodule.span (𝓞 (cyclotomicFixedField K generators)) {I.planted})) ^ 2 / I.weight

def good : Prop :=
  I.normalForm ∧ I.plantedRatio < recoveryDeterminant I.homogeneous.lattice

noncomputable def read (rows : Rows) : Option (RecoveryPoint I.augmented) :=
  recoveryReadPoint I.augmented.basis I.coordinate rows

theorem read_eq (h : I.good) {rows : Rows} (valid : I.augmented.exactRows rows) :
    I.read rows = some I.planted := by
  obtain ⟨mem, last, unique⟩ := I.isolated h.1 h.2
  exact recoveryReadPoint_of_isolated _ _ valid
    (isTerm_iff_library.mpr (I.augmented.lattice.degree.isTerm_term 1)) mem last unique

/-- Successful output from the augmented trial, followed by the integer readout. -/
noncomputable def outcome {n : ℕ} (output : BitVec n) : Option (RecoveryPoint I.augmented) :=
  (Common.said output).bind I.read

/-- Process the homogeneous output first and report only after its certificate passes. -/
noncomputable def certifiedRead (check : Rows → Bool) (homogeneous augmented : Option Rows) :
    Option (RecoveryPoint I.augmented) := do
  let rows ← homogeneous
  if check rows then augmented.bind I.read else none

theorem certifiedRead_correct (normal : I.normalForm) (support : I.plantedRatio ≤ 2 * I.weight)
    (check : Rows → Bool)
    (checks : ∀ rows, I.homogeneous.exactRows rows → check rows = true →
      2 * I.weight < recoveryDeterminant I.homogeneous.lattice)
    {homogeneous augmented : Option Rows}
    (hPublic : ∀ rows ∈ homogeneous, I.homogeneous.exactRows rows)
    (hAugmented : ∀ rows ∈ augmented, I.augmented.exactRows rows) :
    I.certifiedRead check homogeneous augmented = none ∨
      I.certifiedRead check homogeneous augmented = some I.planted := by
  cases homogeneous with
  | none => exact Or.inl rfl
  | some p =>
    cases augmented with
    | none =>
      left
      simp [certifiedRead]
    | some a =>
      by_cases pass : check p = true
      · right
        have separated := support.trans_lt (checks p (hPublic p (by simp)) pass)
        simp [certifiedRead, pass, I.read_eq ⟨normal, separated⟩ (hAugmented a (by simp))]
      · left
        simp [certifiedRead, pass]

/-- Decode the actual outputs of the two independently invoked filtration trials.
A zero word from either call gives explicit failure. -/
noncomputable def certifiedOutcome {p a : ℕ} (check : Rows → Bool)
    (homogeneous : BitVec p) (augmented : BitVec a) : Option (RecoveryPoint I.augmented) :=
  I.certifiedRead check (Common.said homogeneous) (Common.said augmented)

theorem certifiedOutcome_correct {p a : ℕ}
    (normal : I.normalForm) (support : I.plantedRatio ≤ 2 * I.weight)
    (G : Matrix (Fin I.homogeneous.dimension) (Fin I.homogeneous.dimension) ℚ)
    (gram : ∀ i j, (G i j : ℝ) =
      I.homogeneous.lattice.metric.inner (I.homogeneous.basis i) (I.homogeneous.basis j))
    {cs w : ℚ} (cs_eq : (cs : ℝ) = intCovol (cyclotomicFixedField K generators) ^ 2)
    (w_eq : (w : ℝ) = I.weight ^ 2)
    (homogeneous : BitVec p) (augmented : BitVec a)
    (h₁ : homogeneous = 0 ∨ ∃ rows, I.homogeneous.exactRows rows ∧ Says homogeneous rows)
    (h₂ : augmented = 0 ∨ ∃ rows, I.augmented.exactRows rows ∧ Says augmented rows) :
    let out := I.certifiedOutcome
      (recoveryCheck G cs w (finrank ℚ (cyclotomicFixedField K generators))) homogeneous augmented
    out = none ∨ out = some I.planted := by
  have valid {n : ℕ} (out : BitVec n) (exactRows : Rows → Prop)
      (h : out = 0 ∨ ∃ rows, exactRows rows ∧ Says out rows) :
      ∀ rows ∈ (Common.said out : Option Rows), exactRows rows := by
    rcases h with rfl | ⟨rows, ok, spells⟩
    · have eq : (Common.said (0 : BitVec n) : Option Rows) = none := Common.said_zero
      rw [eq]
      simp
    · rw [Common.said_eq_some.mpr spells]
      simpa using ok
  apply I.certifiedRead_correct normal support
  · intro rows exactRows pass
    have positive : 0 < I.homogeneous.lattice.rank :=
      I.homogeneous.full.symm ▸ I.homogeneous.positive
    exact (recoveryCheck_iff I.homogeneous.lattice I.homogeneous.basis positive
      exactRows G gram I.weight_pos cs_eq w_eq).mp pass
  · exact valid _ _ h₁
  · exact valid _ _ h₂

/-- The normal-form check gates both filtration trials. The homogeneous
certificate gates all successful returns from the augmented trial. -/
noncomputable def runCertified {p a : ℕ} (normal : Bool) (check : Rows → Bool)
    (homogeneous : BitVec p) (augmented : BitVec a) : Option (RecoveryPoint I.augmented) :=
  if normal then I.certifiedOutcome check homogeneous augmented else none

theorem runCertified_correct {p a : ℕ}
    (normal : Bool) (hNormal : normal = true → I.normalForm)
    (support : I.plantedRatio ≤ 2 * I.weight)
    (conj : cyclotomicFixedField K generators →+* cyclotomicFixedField K generators)
    (conjugates : ∀ (v : cyclotomicFixedField K generators →+* ℂ) x, v (conj x) = star (v x))
    {weightSq : ℚ} (weight_eq : (weightSq : ℝ) = I.weight ^ 2)
    {P : Prog Empty Empty} {κ₁ κ₂ T₁ T₂ : ℕ} {input₁ input₂ : List Word}
    (run₁ : Finds P [κ₁] T₁ input₁
      (fun out : BitVec p => ∃ rows, I.homogeneous.exactRows rows ∧ Says out rows))
    (run₂ : Finds P [κ₂] T₂ input₂
      (fun out : BitVec a => ∃ rows, I.augmented.exactRows rows ∧ Says out rows))
    {o₁ : RunOutcome Arity.empty p} {o₂ : RunOutcome Arity.empty a}
    (mem₁ : o₁ ∈ runs P [κ₁] T₁ input₁ p) (nz₁ : o₁.weight ≠ 0)
    (mem₂ : o₂ ∈ runs P [κ₂] T₂ input₂ a) (nz₂ : o₂.weight ≠ 0) :
    let G := recoveryTraceGram I.homogeneous.lattice I.homogeneous.basis I.homogeneous.gram conj
    let F := cyclotomicFixedField K generators
    let check := recoveryCheck G (recoveryScalarCovolSq F) weightSq (finrank ℚ F)
    let result := I.runCertified normal check o₁.out o₂.out
    result = none ∨ result = some I.planted := by
  intro G F check result
  by_cases h : normal = true
  · change (if normal then _ else none) = none ∨ (if normal then _ else none) = some I.planted
    simp only [h, ↓reduceIte]
    exact I.certifiedOutcome_correct (hNormal h) support G
      (recoveryTraceGram_eq _ _ _ _ I.homogeneous.gram_eq conjugates)
      (recoveryScalarCovolSq_eq F) weight_eq _ _
      (run₁.never_wrong o₁ mem₁ nz₁) (run₂.never_wrong o₂ mem₂ nz₂)
  · left
    simp [result, runCertified, h]

theorem runCertified_eq_some {p a : ℕ}
    (normal : Bool) (hNormal : normal = true → I.normalForm)
    (support : I.plantedRatio ≤ 2 * I.weight)
    (conj : cyclotomicFixedField K generators →+* cyclotomicFixedField K generators)
    (conjugates : ∀ (v : cyclotomicFixedField K generators →+* ℂ) x, v (conj x) = star (v x))
    {weightSq : ℚ} (weight_eq : (weightSq : ℝ) = I.weight ^ 2)
    (hNorm : normal = true)
    (cert : 2 * I.weight < recoveryDeterminant I.homogeneous.lattice)
    {o₁ : BitVec p} (h₁ : ∃ rows, I.homogeneous.exactRows rows ∧ Says o₁ rows)
    {o₂ : BitVec a} (h₂ : ∃ rows, I.augmented.exactRows rows ∧ Says o₂ rows) :
    let G := recoveryTraceGram I.homogeneous.lattice I.homogeneous.basis I.homogeneous.gram conj
    let F := cyclotomicFixedField K generators
    let check := recoveryCheck G (recoveryScalarCovolSq F) weightSq (finrank ℚ F)
    I.runCertified normal check o₁ o₂ = some I.planted := by
  intro G F check
  obtain ⟨rows₁, exact₁, spells₁⟩ := h₁
  obtain ⟨rows₂, exact₂, spells₂⟩ := h₂
  have positive : 0 < I.homogeneous.lattice.rank :=
    I.homogeneous.full.symm ▸ I.homogeneous.positive
  have pass : check rows₁ = true :=
    (recoveryCheck_iff I.homogeneous.lattice I.homogeneous.basis positive
      exact₁ G (recoveryTraceGram_eq _ _ _ _ I.homogeneous.gram_eq conjugates)
      I.weight_pos (recoveryScalarCovolSq_eq F) weight_eq).mpr cert
  have separated : I.plantedRatio < recoveryDeterminant I.homogeneous.lattice :=
    support.trans_lt cert
  simp [runCertified, certifiedOutcome, certifiedRead, hNorm,
    Common.said_eq_some.mpr spells₁, Common.said_eq_some.mpr spells₂,
    pass, I.read_eq ⟨hNormal hNorm, separated⟩ exact₂]

end CertifiedRecoveryInstance

/-- Uniform resource-bounded recovery trials for the two queries in Theorem 1.
A successful augmented trial followed by the coordinate-one readout recovers
the planted point with probability at least one half on a good instance. -/
theorem certifiedRecovery_trials :
    ∃ (P : Prog Empty Empty) (e : ℕ), ∀ k : ℕ, 1 ≤ k → ∃ C > (0 : ℝ),
      ∀ (m b : ℕ) [NeZero m], 2 ≤ m → 2 ≤ b → TotientSmooth m b →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ m) (generators : List (ZMod m)ˣ)
        (I : CertifiedRecoveryInstance (K := K) generators k) (κ : ℕ),
      let budget (q : RecoveryQuery (K := K) generators k) :=
        Real.exp (C * periodSmoothSize m b ^ 2) * (1 + (κ : ℝ) + bitSize (q.input root)) ^ e
      SolvesWithin P κ (I.homogeneous.input root) (budget I.homogeneous) I.homogeneous.exactRows ∧
      SolvesWithin P κ (I.augmented.input root) (budget I.augmented) I.augmented.exactRows ∧
      (I.good → ∀ input, Gives κ input (I.augmented.input root) →
        ∃ n, Within P [κ] input (budget I.augmented) (budget I.augmented)
          (fun chance : (BitVec n → Prop) → ℝ =>
            chance (fun out => I.outcome out = none ∨ I.outcome out = some I.planted) = 1 ∧
            1 / 2 ≤ chance (fun out => I.outcome out = some I.planted))) := by
  obtain ⟨P, e, bound⟩ := smoothTotientFiltration_explicit_within
  refine ⟨P, e, fun k hk => ?_⟩
  obtain ⟨C, hC, run⟩ := bound k hk
  refine ⟨C, hC, ?_⟩
  intro m b inst hm hb smooth K field numberField cyclotomic ζ root generators I κ budget
  have trial (q : RecoveryQuery (K := K) generators k) :
      SolvesWithin P κ (q.input root) (budget q) q.exactRows :=
    run b hb m hm smooth K ζ root generators q.rank q.dimension q.positive q.rank_le
      q.lattice q.basis q.gram q.full q.gram_eq κ
  refine ⟨trial I.homogeneous, trial I.augmented, ?_⟩
  intro good input written
  have run : SolvesWithZeroError P κ (I.augmented.input root)
      (budget I.augmented) I.augmented.exactRows :=
    SolvesWithZeroError.of_pos fun _ => trial I.augmented
  obtain ⟨n,qubits,T,time,halts,sure,likely⟩ := run input written
  have succeeds (out : BitVec n) (h : ∃ rows, I.augmented.exactRows rows ∧ Says out rows) :
      I.outcome out = some I.planted := by
    obtain ⟨rows,exactRows,spells⟩ := h
    simp [CertifiedRecoveryInstance.outcome, Common.said_eq_some.mpr spells, I.read_eq good exactRows]
  have fails : I.outcome (0 : BitVec n) = none := by
    unfold CertifiedRecoveryInstance.outcome
    have eq : (Common.said (0 : BitVec n) : Option Rows) = none := Common.said_zero
    rw [eq]
    rfl
  refine ⟨n,qubits,T,time,halts,?_,likely.trans (outputWeight_mono succeeds)⟩
  refine (outputWeight_le_one _).antisymm (sure.ge.trans (outputWeight_mono ?_))
  rintro out (rfl | h)
  · exact Or.inl fails
  · exact Or.inr (succeeds out h)

theorem certifiedRecovery_degree_trials :
    ∃ (P : Prog Empty Empty) (e : ℕ), ∀ k : ℕ, 1 ≤ k → ∃ C > (0 : ℝ),
      ∀ (m b : ℕ) [NeZero m], 2 ≤ m → 2 ≤ b →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ m) (generators : List (ZMod m)ˣ),
        DegreeSmooth (finrank ℚ (cyclotomicFixedField K generators)) b →
      ∀ (I : CertifiedRecoveryInstance (K := K) generators k) (κ : ℕ),
      let budget (q : RecoveryQuery (K := K) generators k) :=
        Real.exp (C * periodSmoothSize m b ^ 2) * (1 + (κ : ℝ) + bitSize (q.input root)) ^ e
      SolvesWithin P κ (I.homogeneous.input root) (budget I.homogeneous) I.homogeneous.exactRows ∧
      SolvesWithin P κ (I.augmented.input root) (budget I.augmented) I.augmented.exactRows ∧
      (I.good → ∀ input, Gives κ input (I.augmented.input root) →
        ∃ n, Within P [κ] input (budget I.augmented) (budget I.augmented)
          (fun chance : (BitVec n → Prop) → ℝ =>
            chance (fun out => I.outcome out = none ∨ I.outcome out = some I.planted) = 1 ∧
            1 / 2 ≤ chance (fun out => I.outcome out = some I.planted))) := by
  obtain ⟨P, e, bound⟩ := smoothDegreeFiltration_explicit_within
  refine ⟨P, e, fun k hk => ?_⟩
  obtain ⟨C, hC, run⟩ := bound k hk
  refine ⟨C, hC, ?_⟩
  intro m b inst hm hb K field numberField cyclotomic ζ root generators smooth I κ budget
  have trial (q : RecoveryQuery (K := K) generators k) :
      SolvesWithin P κ (q.input root) (budget q) q.exactRows :=
    run b hb m hm K ζ root generators smooth q.rank q.dimension q.positive q.rank_le
      q.lattice q.basis q.gram q.full q.gram_eq κ
  refine ⟨trial I.homogeneous, trial I.augmented, ?_⟩
  intro good input written
  have run : SolvesWithZeroError P κ (I.augmented.input root)
      (budget I.augmented) I.augmented.exactRows :=
    SolvesWithZeroError.of_pos fun _ => trial I.augmented
  obtain ⟨n,qubits,T,time,halts,sure,likely⟩ := run input written
  have succeeds (out : BitVec n) (h : ∃ rows, I.augmented.exactRows rows ∧ Says out rows) :
      I.outcome out = some I.planted := by
    obtain ⟨rows,exactRows,spells⟩ := h
    simp [CertifiedRecoveryInstance.outcome, Common.said_eq_some.mpr spells, I.read_eq good exactRows]
  have fails : I.outcome (0 : BitVec n) = none := by
    unfold CertifiedRecoveryInstance.outcome
    have eq : (Common.said (0 : BitVec n) : Option Rows) = none := Common.said_zero
    rw [eq]
    rfl
  refine ⟨n,qubits,T,time,halts,?_,likely.trans (outputWeight_mono succeeds)⟩
  refine (outputWeight_le_one _).antisymm (sure.ge.trans (outputWeight_mono ?_))
  rintro out (rfl | h)
  · exact Or.inl fails
  · exact Or.inr (succeeds out h)

end Trials

open OneField Real in
/-- Charge query writing and readout to the same budget as up to two filtration trials.
The numerical hypotheses bound the written lengths and deterministic work in the
manuscript's bit model, including any certificate arithmetic in the readout. -/
theorem certifiedRecovery_cost {m b B a e d : ℕ} (hm : 2 ≤ m) (hb : 2 ≤ b)
    (ha : 1 ≤ a) {C : ℝ} (hC : 0 ≤ C)
    {write query₁ query₂ trial₁ trial₂ output₁ output₂ read : ℝ}
    (hwrite : write ≤ (m : ℝ)^a * (1 + (B : ℝ))^a)
    (hq₁ : 0 ≤ query₁) (hq₂ : 0 ≤ query₂)
    (len₁ : query₁ ≤ (m : ℝ)^a * (1 + (B : ℝ))^a)
    (len₂ : query₂ ≤ (m : ℝ)^a * (1 + (B : ℝ))^a)
    (ht₁ : trial₁ ≤ exp (C * periodSmoothSize m b ^ 2) * query₁^e)
    (ht₂ : trial₂ ≤ exp (C * periodSmoothSize m b ^ 2) * query₂^e)
    (ho₁ : output₁ ≤ trial₁) (ho₂ : output₂ ≤ trial₂)
    (post_nonneg : 0 ≤ 1 + (B : ℝ) + query₁ + query₂ + output₁ + output₂)
    (hread : read ≤ (1 + (B : ℝ) + query₁ + query₂ + output₁ + output₂)^d) :
    let E := (a * (e + 1)) * (d + 1)
    let D := ((a * (e + 1) : ℕ) + 4*C) * (d+1) + log (4 * 5^(d+1))
    write + trial₁ + trial₂ + read ≤ exp (D * periodSmoothSize m b ^ 2) * (1 + (B : ℝ))^E := by
  intro E D
  let L : ℝ := 1 + (B : ℝ)
  let S := periodSmoothSize m b
  let Q := (m : ℝ)^a * L^a
  let A : ℕ := a * (e+1)
  let C' : ℝ := (A : ℝ) + 4*C
  let H : ℝ := exp (C'*S^2) * L^A
  have oneL : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) B]
  have oneM : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have LQ : L ≤ Q := (le_self_pow₀ oneL (by omega : a ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ oneM))
  have oneQ := oneL.trans LQ
  have QH : exp (C*S^2)*Q^(e+1) ≤ H := by
    have hz := hermitian_conductor_cost (m := m) (n := m) hm (by omega)
      (by omega) (b := (b : ℝ)) (by exact_mod_cast (show 1 ≤ b by omega)) hC A
    dsimp [Q, H, C', A, S]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact (mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right
      (by simpa only [A, periodSmoothSize, mul_comm] using hz) (by positivity))
  have expOne : 1 ≤ exp (C*S^2) := one_le_exp (by positivity)
  have lenH : Q ≤ H := (le_self_pow₀ oneQ (Nat.succ_ne_zero e)).trans
    ((le_mul_of_one_le_left (by positivity) expOne).trans QH)
  have pH (q : ℝ) (qpos : 0 ≤ q) (qle : q ≤ Q) : exp (C*S^2)*q^e ≤ H :=
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ qpos qle _).trans
      (pow_le_pow_right₀ oneQ (Nat.le_succ e))) (exp_pos _).le).trans QH
  have t₁ := ht₁.trans (pH _ hq₁ len₁)
  have t₂ := ht₂.trans (pH _ hq₂ len₂)
  have oneH := oneQ.trans lenH
  have combined : L + query₁ + query₂ + output₁ + output₂ ≤ 5*H := by
    linarith [LQ.trans lenH, len₁.trans lenH, len₂.trans lenH, ho₁.trans t₁, ho₂.trans t₂]
  have fiveH : 1 ≤ 5*H := by linarith
  have readH : read ≤ (5*H)^(d+1) := hread.trans
    ((pow_le_pow_left₀ post_nonneg combined _).trans (pow_le_pow_right₀ fiveH (Nat.le_succ d)))
  have hH : H ≤ (5*H)^(d+1) :=
    (show H ≤ 5*H by linarith).trans (le_self_pow₀ fiveH (Nat.succ_ne_zero d))
  calc
    write + trial₁ + trial₂ + read ≤ 4*(5*H)^(d+1) := by
      linarith [hwrite.trans (lenH.trans hH), t₁.trans hH, t₂.trans hH]
    _ ≤ exp (D*S^2)*L^E := by
      have lf : 0 ≤ log (4 * 5^(d+1) : ℝ) := log_nonneg
        (by have := one_le_pow₀ (n := d+1) (show (1 : ℝ) ≤ 5 by norm_num); linarith)
      have sOne : 1 ≤ S := periodSmoothSize_one_le (by omega) hb
      have ss : 1 ≤ S^2 := by nlinarith
      have ef : log (4 * 5^(d+1) : ℝ) + (C'*S^2)*(d+1) ≤ D*S^2 := by
        change _ ≤ (C' * (↑d+1) + log (4 * 5^(d+1) : ℝ))*S^2
        linarith [mul_le_mul_of_nonneg_left ss lf]
      dsimp only [H]
      rw [mul_pow, mul_pow, ← pow_mul, ← exp_nat_mul, ← mul_assoc,
        ← exp_log (show (0 : ℝ) < 4*5^(d+1) by positivity), ← mul_assoc, ← exp_add]
      push_cast
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by
        linarith only [ef, mul_comm (C'*S^2) ((d : ℝ)+1)])) (by positivity)

open OneField Real in
/-- Theorem 1, certified recovery with two filtrations. The host supplies the
written queries and the polynomial costs of query writing and readout. The
same filtration program is used for both calls, including at CM fields. -/
theorem certifiedRecovery (a d : ℕ) (ha : 1 ≤ a) :
    ∃ (P : Prog Empty Empty) (E : ℕ), ∀ k : ℕ, 1 ≤ k → ∃ D > (0 : ℝ),
      ∀ (m b B : ℕ) [NeZero m], 2 ≤ m → 2 ≤ b → TotientSmooth m b →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ m) (generators : List (ZMod m)ˣ)
        (I : CertifiedRecoveryInstance (K := K) generators k)
        (normal : Bool), (normal = true → I.normalForm) →
      ∀ (weightSq : ℚ), (weightSq : ℝ) = I.weight ^ 2 → I.plantedRatio ≤ 2*I.weight →
      ∀ (κ₁ κ₂ : ℕ) (input₁ input₂ : List Word),
        Gives κ₁ input₁ (I.homogeneous.input root) →
        Gives κ₂ input₂ (I.augmented.input root) →
      ∀ (write : ℝ) (read : ℕ → ℕ → ℝ),
        0 ≤ write → (∀ p t, 0 ≤ read p t) →
      let q₁ := (1 : ℝ) + κ₁ + bitSize (I.homogeneous.input root)
      let q₂ := (1 : ℝ) + κ₂ + bitSize (I.augmented.input root)
      let limit := (m : ℝ)^a * (1 + (B : ℝ))^a
      write ≤ limit → q₁ ≤ limit → q₂ ≤ limit →
      (∀ p t, read p t ≤ (1 + (B : ℝ) + q₁ + q₂ + p + t)^d) →
      let budget := exp (D * periodSmoothSize m b ^ 2) * (1 + (B : ℝ))^E
      ∃ p t T₁ T₂ : ℕ,
        QubitsOn P [κ₁] input₁ budget ∧ QubitsOn P [κ₂] input₂ budget ∧
        HaltsOn P [κ₁] input₁ T₁ ∧ HaltsOn P [κ₂] input₂ T₂ ∧
        write + T₁ + T₂ + read p t ≤ budget ∧
        ∃ conj : cyclotomicFixedField K generators →+* cyclotomicFixedField K generators,
          (∀ (v : cyclotomicFixedField K generators →+* ℂ) x, v (conj x) = star (v x)) ∧
          let G := recoveryTraceGram I.homogeneous.lattice I.homogeneous.basis I.homogeneous.gram conj
          let F := cyclotomicFixedField K generators
          let check := recoveryCheck G (recoveryScalarCovolSq F) weightSq (finrank ℚ F)
          (∀ o₁ ∈ runs P [κ₁] T₁ input₁ p, o₁.weight ≠ 0 →
          ∀ o₂ ∈ runs P [κ₂] T₂ input₂ t, o₂.weight ≠ 0 →
            let result := I.runCertified normal check o₁.out o₂.out
            result = none ∨ result = some I.planted) ∧
          (1 / 2 : ℝ) ≤ outputWeight P [κ₁] T₁ input₁
            (fun out : BitVec p => ∃ rows, I.homogeneous.exactRows rows ∧ Says out rows) ∧
          (1 / 2 : ℝ) ≤ outputWeight P [κ₂] T₂ input₂
            (fun out : BitVec t => ∃ rows, I.augmented.exactRows rows ∧ Says out rows) ∧
          (normal = true → 2 * I.weight < recoveryDeterminant I.homogeneous.lattice →
            ∀ o₁ : BitVec p, (∃ rows, I.homogeneous.exactRows rows ∧ Says o₁ rows) →
            ∀ o₂ : BitVec t, (∃ rows, I.augmented.exactRows rows ∧ Says o₂ rows) →
              I.runCertified normal check o₁ o₂ = some I.planted) := by
  obtain ⟨P, e, solver⟩ := certifiedRecovery_trials
  refine ⟨P, a*(e+1)*(d+1), fun k hk => ?_⟩
  obtain ⟨C, hC, trials⟩ := solver k hk
  let D : ℝ := ((a * (e + 1) : ℕ) + 4*C) * (d+1) + log (4 * 5^(d+1))
  have log_nonneg' : 0 ≤ log (4 * 5^(d+1) : ℝ) :=
    log_nonneg (by have := one_le_pow₀ (n := d+1) (show (1 : ℝ) ≤ 5 by norm_num); linarith)
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro m b B inst hm hb smooth K field numberField cyclotomic ζ root generators I
    normal nf weightSq wEq support κ₁ κ₂ input₁ input₂ in₁ in₂
    write read write0 read0 q₁ q₂ limit writes len₁ len₂ reads budget
  let S := periodSmoothSize m b
  let cap₁ := exp (C * S^2) * q₁^e
  let cap₂ := exp (C * S^2) * q₂^e
  have q₁0 : 0 ≤ q₁ := by dsimp [q₁]; positivity
  have q₂0 : 0 ≤ q₂ := by dsimp [q₂]; positivity
  have cap₁0 : 0 ≤ cap₁ := by positivity
  have cap₂0 : 0 ≤ cap₂ := by positivity
  obtain ⟨memory₁,T₁,p,time₁,width₁,halts₁,run₁⟩ :=
    (trials m b hm hb smooth K ζ root generators I κ₁).1 input₁ in₁
  obtain ⟨memory₂,T₂,t,time₂,width₂,halts₂,run₂⟩ :=
    (trials m b hm hb smooth K ζ root generators I κ₂).2.1 input₂ in₂
  have total : write + cap₁ + cap₂ + read p t ≤ budget :=
    certifiedRecovery_cost hm hb ha hC.le writes q₁0 q₂0 len₁ len₂
      le_rfl le_rfl width₁ width₂ (by positivity) (reads p t)
  have mem₁ : cap₁ ≤ budget := by linarith [read0 p t]
  have mem₂ : cap₂ ≤ budget := by linarith [read0 p t]
  refine ⟨p,t,T₁,T₂,fun fuel x hx => (memory₁ fuel x hx).trans mem₁,
    fun fuel x hx => (memory₂ fuel x hx).trans mem₂,halts₁,halts₂,?_,?_⟩
  · linarith
  · obtain ⟨conj, applies⟩ := recoverySubfield_conj (K := K) (generators := generators)
    exact ⟨conj, applies,
      fun _ h₁ nz₁ _ h₂ nz₂ =>
        I.runCertified_correct normal nf support conj applies wEq run₁ run₂ h₁ nz₁ h₂ nz₂,
      run₁.succeeds, run₂.succeeds,
      fun hNorm cert _ h₁ _ h₂ =>
        I.runCertified_eq_some normal nf support conj applies wEq hNorm cert h₁ h₂⟩

open OneField Real in
/-- Theorem 3, certified recovery with two filtrations. The host supplies the
written queries and the polynomial costs of query writing and readout. The
same filtration program is used for both calls, including at CM fields. -/
theorem certifiedRecovery_degree (a d : ℕ) (ha : 1 ≤ a) :
    ∃ (P : Prog Empty Empty) (E : ℕ), ∀ k : ℕ, 1 ≤ k → ∃ D > (0 : ℝ),
      ∀ (m b B : ℕ) [NeZero m], 2 ≤ m → 2 ≤ b →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ m) (generators : List (ZMod m)ˣ),
        DegreeSmooth (finrank ℚ (cyclotomicFixedField K generators)) b →
      ∀ (I : CertifiedRecoveryInstance (K := K) generators k)
        (normal : Bool), (normal = true → I.normalForm) →
      ∀ (weightSq : ℚ), (weightSq : ℝ) = I.weight ^ 2 → I.plantedRatio ≤ 2*I.weight →
      ∀ (κ₁ κ₂ : ℕ) (input₁ input₂ : List Word),
        Gives κ₁ input₁ (I.homogeneous.input root) →
        Gives κ₂ input₂ (I.augmented.input root) →
      ∀ (write : ℝ) (read : ℕ → ℕ → ℝ),
        0 ≤ write → (∀ p t, 0 ≤ read p t) →
      let q₁ := (1 : ℝ) + κ₁ + bitSize (I.homogeneous.input root)
      let q₂ := (1 : ℝ) + κ₂ + bitSize (I.augmented.input root)
      let limit := (m : ℝ)^a * (1 + (B : ℝ))^a
      write ≤ limit → q₁ ≤ limit → q₂ ≤ limit →
      (∀ p t, read p t ≤ (1 + (B : ℝ) + q₁ + q₂ + p + t)^d) →
      let budget := exp (D * periodSmoothSize m b ^ 2) * (1 + (B : ℝ))^E
      ∃ p t T₁ T₂ : ℕ,
        QubitsOn P [κ₁] input₁ budget ∧ QubitsOn P [κ₂] input₂ budget ∧
        HaltsOn P [κ₁] input₁ T₁ ∧ HaltsOn P [κ₂] input₂ T₂ ∧
        write + T₁ + T₂ + read p t ≤ budget ∧
        ∃ conj : cyclotomicFixedField K generators →+* cyclotomicFixedField K generators,
          (∀ (v : cyclotomicFixedField K generators →+* ℂ) x, v (conj x) = star (v x)) ∧
          let G := recoveryTraceGram I.homogeneous.lattice I.homogeneous.basis I.homogeneous.gram conj
          let F := cyclotomicFixedField K generators
          let check := recoveryCheck G (recoveryScalarCovolSq F) weightSq (finrank ℚ F)
          (∀ o₁ ∈ runs P [κ₁] T₁ input₁ p, o₁.weight ≠ 0 →
          ∀ o₂ ∈ runs P [κ₂] T₂ input₂ t, o₂.weight ≠ 0 →
            let result := I.runCertified normal check o₁.out o₂.out
            result = none ∨ result = some I.planted) ∧
          (1 / 2 : ℝ) ≤ outputWeight P [κ₁] T₁ input₁
            (fun out : BitVec p => ∃ rows, I.homogeneous.exactRows rows ∧ Says out rows) ∧
          (1 / 2 : ℝ) ≤ outputWeight P [κ₂] T₂ input₂
            (fun out : BitVec t => ∃ rows, I.augmented.exactRows rows ∧ Says out rows) ∧
          (normal = true → 2 * I.weight < recoveryDeterminant I.homogeneous.lattice →
            ∀ o₁ : BitVec p, (∃ rows, I.homogeneous.exactRows rows ∧ Says o₁ rows) →
            ∀ o₂ : BitVec t, (∃ rows, I.augmented.exactRows rows ∧ Says o₂ rows) →
              I.runCertified normal check o₁ o₂ = some I.planted) := by
  obtain ⟨P, e, solver⟩ := certifiedRecovery_degree_trials
  refine ⟨P, a*(e+1)*(d+1), fun k hk => ?_⟩
  obtain ⟨C, hC, trials⟩ := solver k hk
  let D : ℝ := ((a * (e + 1) : ℕ) + 4*C) * (d+1) + log (4 * 5^(d+1))
  have log_nonneg' : 0 ≤ log (4 * 5^(d+1) : ℝ) :=
    log_nonneg (by have := one_le_pow₀ (n := d+1) (show (1 : ℝ) ≤ 5 by norm_num); linarith)
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro m b B inst hm hb K field numberField cyclotomic ζ root generators smooth I
    normal nf weightSq wEq support κ₁ κ₂ input₁ input₂ in₁ in₂
    write read write0 read0 q₁ q₂ limit writes len₁ len₂ reads budget
  let S := periodSmoothSize m b
  let cap₁ := exp (C * S^2) * q₁^e
  let cap₂ := exp (C * S^2) * q₂^e
  have q₁0 : 0 ≤ q₁ := by dsimp [q₁]; positivity
  have q₂0 : 0 ≤ q₂ := by dsimp [q₂]; positivity
  have cap₁0 : 0 ≤ cap₁ := by positivity
  have cap₂0 : 0 ≤ cap₂ := by positivity
  obtain ⟨memory₁,T₁,p,time₁,width₁,halts₁,run₁⟩ :=
    (trials m b hm hb K ζ root generators smooth I κ₁).1 input₁ in₁
  obtain ⟨memory₂,T₂,t,time₂,width₂,halts₂,run₂⟩ :=
    (trials m b hm hb K ζ root generators smooth I κ₂).2.1 input₂ in₂
  have total : write + cap₁ + cap₂ + read p t ≤ budget :=
    certifiedRecovery_cost hm hb ha hC.le writes q₁0 q₂0 len₁ len₂
      le_rfl le_rfl width₁ width₂ (by positivity) (reads p t)
  have mem₁ : cap₁ ≤ budget := by linarith [read0 p t]
  have mem₂ : cap₂ ≤ budget := by linarith [read0 p t]
  refine ⟨p,t,T₁,T₂,fun fuel x hx => (memory₁ fuel x hx).trans mem₁,
    fun fuel x hx => (memory₂ fuel x hx).trans mem₂,halts₁,halts₂,?_,?_⟩
  · linarith
  · obtain ⟨conj, applies⟩ := recoverySubfield_conj (K := K) (generators := generators)
    exact ⟨conj, applies,
      fun _ h₁ nz₁ _ h₂ nz₂ =>
        I.runCertified_correct normal nf support conj applies wEq run₁ run₂ h₁ nz₁ h₂ nz₂,
      run₁.succeeds, run₂.succeeds,
      fun hNorm cert _ h₁ _ h₂ =>
        I.runCertified_eq_some normal nf support conj applies wEq hNorm cert h₁ h₂⟩

section ScalarSamples

variable {R : Type} [CommRing R]

/-- The scalar normal form and secret readout over the residue ring. -/
theorem recovery_normalForm (a₁ : Rˣ) (a₂ s e₁ e₂ : R) :
    let u₁ := (a₁ : R) * s + e₁
    let u₂ := a₂ * s + e₂
    let A := a₂ * ((a₁⁻¹ : Rˣ) : R)
    u₂ - A * u₁ = e₂ - A * e₁ ∧ ((a₁⁻¹ : Rˣ) : R) * (u₁ - e₁) = s := by
  dsimp only
  have h₁ : ((a₁⁻¹ : Rˣ) : R) * ↑a₁ = 1 := Units.inv_mul a₁
  constructor
  · rw [mul_add, ← mul_assoc (a₂ * ↑a₁⁻¹) (a₁ : R) s, mul_assoc a₂, h₁, mul_one]
    abel
  · rw [add_sub_cancel_right, ← mul_assoc, h₁, one_mul]

end ScalarSamples

section Probability

open MeasureTheory
open scoped ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Corollary 1. A conditional union bound followed by a single filtration
trial. The bad-event bounds are written after multiplication by the
probability of successful normal form, so they also apply when it is zero. -/
theorem certifiedRecovery_oneTrial_probability {U G lat noise : Set Ω}
    (hU : MeasurableSet U) (hG : MeasurableSet G)
    {εnf εlat εnoise : ℝ≥0∞}
    (normal : μ Uᶜ ≤ εnf)
    (publicBad : μ (U ∩ lat) ≤ μ U * εlat)
    (noiseBad : μ (U ∩ noise) ≤ μ U * εnoise)
    (cover : U \ G ⊆ lat ∪ noise)
    {success : Ω → ℝ} (good : ∀ x ∈ U ∩ G, 1/2 ≤ success x) :
    (1/2 : ℝ≥0∞) * (1 - εnf) * (1 - (εlat + εnoise)) ≤
      ∫⁻ x, ENNReal.ofReal (success x) ∂μ := by
  have bad : μ (U \ G) ≤ μ U * (εlat + εnoise) := by
    calc
      μ (U \ G) ≤ μ ((U ∩ lat) ∪ (U ∩ noise)) := by
        apply measure_mono
        intro x hx
        rcases cover hx with hl | hn
        · exact Or.inl ⟨hx.1, hl⟩
        · exact Or.inr ⟨hx.1, hn⟩
      _ ≤ μ (U ∩ lat) + μ (U ∩ noise) := measure_union_le _ _
      _ ≤ μ U * (εlat + εnoise) := by rw [mul_add]; exact add_le_add publicBad noiseBad
  have massU : 1 - εnf ≤ μ U := by
    calc
      _ ≤ 1 - μ Uᶜ := tsub_le_tsub_left normal _
      _ = μ U := by
        have eq := measure_compl (μ := μ) hU.compl (measure_ne_top μ Uᶜ)
        rw [compl_compl, measure_univ] at eq
        exact eq.symm
  have massGood : μ U * (1 - (εlat + εnoise)) ≤ μ (U ∩ G) := by
    rw [ENNReal.mul_sub (fun _ _ => measure_ne_top μ _), mul_one]
    exact (tsub_le_tsub_left bad _).trans (by
      have eq : U \ (U \ G) = U ∩ G := by ext x; by_cases hx : x ∈ U <;> simp [hx]
      rw [← eq]
      exact le_measure_sdiff)
  calc
    _ = (1/2 : ℝ≥0∞) * ((1 - εnf) * (1 - (εlat + εnoise))) := mul_assoc ..
    _ ≤ (1/2 : ℝ≥0∞) * μ (U ∩ G) :=
      mul_le_mul' le_rfl ((mul_le_mul' massU le_rfl).trans massGood)
    _ = ∫⁻ x, (U ∩ G).indicator (fun _ => (1/2 : ℝ≥0∞)) x ∂μ :=
      (lintegral_indicator_const (hU.inter hG) _).symm
    _ ≤ _ := lintegral_mono fun x => by
      by_cases hx : x ∈ U ∩ G
      · rw [Set.indicator_of_mem hx]
        simpa using ENNReal.ofReal_le_ofReal (good x hx)
      · rw [Set.indicator_of_notMem hx]
        exact zero_le

end Probability

end PrimeFiltration
