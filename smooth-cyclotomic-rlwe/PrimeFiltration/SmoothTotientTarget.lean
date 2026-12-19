import PaperDefs.P01.PartThree
import PaperDetails.P01.ZeroError
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

namespace PrimeFiltration

open QL QL.P01 NumberField Module

/-- Intrinsic smoothness bounds the prime divisors of the field degree. -/
def DegreeSmooth (n : ℕ) (b : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ n → (q : ℝ) ≤ b

theorem DegreeSmooth.of_dvd {n d : ℕ} {b : ℝ}
    (h : DegreeSmooth n b) (dvd : d ∣ n) : DegreeSmooth d b :=
  fun q prime divides => h q prime (divides.trans dvd)

/-- Smoothness of the totient, expressed by bounding its prime divisors. -/
def TotientSmooth (m : ℕ) (b : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ m.totient → (q : ℝ) ≤ b

/-- The intermediate field specified by a list of cyclotomic automorphism exponents. -/
noncomputable def cyclotomicFixedField {m : ℕ} [NeZero m]
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (generators : List (ZMod m)ˣ) : IntermediateField ℚ K :=
  IntermediateField.fixedField ((IsCyclotomicExtension.Rat.galEquivZMod m K).comapSubgroup
    (Subgroup.closure {u | u ∈ generators}))

/-- Every intermediate field is described by some finite list of unit exponents. -/
theorem exists_cyclotomicFixedField {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (F : IntermediateField ℚ K) : ∃ generators, cyclotomicFixedField (m := m) K generators = F := by
  classical
  let := IsCyclotomicExtension.isGalois {m} ℚ K
  let e := IsCyclotomicExtension.Rat.galEquivZMod m K
  let H := e.mapSubgroup F.fixingSubgroup
  refine ⟨H.carrier.toFinite.toFinset.toList, ?_⟩
  have mem : {u | u ∈ H.carrier.toFinite.toFinset.toList} = H.carrier := by ext; simp
  unfold cyclotomicFixedField
  rw [mem, show Subgroup.closure H.carrier = H from Subgroup.closure_eq H]
  change IntermediateField.fixedField (e.comapSubgroup (e.mapSubgroup F.fixingSubgroup)) = F
  rw [← IsGalois.fixedField_fixingSubgroup F]
  apply congrArg IntermediateField.fixedField
  rw [IsGalois.fixedField_fixingSubgroup]
  ext σ
  change e σ ∈ F.fixingSubgroup.map e.toMonoidHom ↔ _
  exact ⟨fun ⟨τ, hτ, eq⟩ => e.injective eq ▸ hτ, fun hσ => ⟨σ, hσ, rfl⟩⟩

/-- Read an element in the ambient power basis of the given primitive root. -/
noncomputable def ambientPowerCoords {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (x : K) : List ℚ :=
  let basis := (root.powerBasis ℚ).basis
  List.ofFn fun i => basis.repr x i

/-- The binary input lists the conductor, automorphism exponents, rank, integer basis vectors
and Gram matrix. Every scalar entry is a rational vector in the ambient power basis. -/
abbrev SmoothTotientInput :=
  ℕ × List ℕ × ℕ × List (List (List ℚ)) × List (List (List ℚ))

/-- Output rows are integral coordinates in the supplied basis of the carrier module. -/
def IsFiltrationInBasis {F : Type} [Field F] [NumberField F] {r N : ℕ}
    (U : HermitianLattice F (Fin r) ℂ)
    (basis : Basis (Fin N) ℤ (U.carrierModule.restrictScalars ℤ))
    (rows : List (List (List ℤ))) : Prop :=
  ∃ chain : List U.SaturatedSubmodule,
    List.Forall₂ (fun term W =>
      (∀ row ∈ term, row.length = N) ∧
      W.1.restrictScalars ℤ = Submodule.span ℤ
        {x | ∃ row ∈ term, x = ∑ i : Fin N, row.getD i.val 0 • (basis i : Fin r → F)})
      rows chain ∧
    chain.Pairwise (fun V W => V.1 < W.1) ∧
    ∀ W, W ∈ chain ↔ IsTerm U W

/-- The exact encoding with the promised basis and the field-valued Gram matrix.
The metric already carries the placewise positive-definiteness and conjugacy conditions. -/
noncomputable def smoothTotientInput {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (generators : List (ZMod m)ˣ) {r N : ℕ}
    (U : HermitianLattice (cyclotomicFixedField K generators) (Fin r) ℂ)
    (basis : Basis (Fin N) ℤ (U.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin r) (Fin r) (cyclotomicFixedField K generators)) : SmoothTotientInput :=
  (m, generators.map fun u => (u : ZMod m).val, r,
    List.ofFn fun j => List.ofFn fun i => ambientPowerCoords root ((basis j).val i : K),
    List.ofFn fun i => List.ofFn fun j => ambientPowerCoords root (G i j : K))

/-- A resource bound for one program on every promised input. Each integer basis is supplied
by the caller, and the exponent of its written length belongs to the program. -/
def SolvesCyclotomicFiltrationWith
    (solves : Crypto.Prog Empty Empty → ℕ → SmoothTotientInput → ℝ →
      (List (List (List ℤ)) → Prop) → Prop) (program : Crypto.Prog Empty Empty) (e k : ℕ)
    (smoothBound conductorCost : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m], 2 ≤ m → TotientSmooth m (smoothBound m) →
  ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (ζ : K) (root : IsPrimitiveRoot ζ m) (generators : List (ZMod m)ˣ)
    (r N : ℕ),
    1 ≤ r → r ≤ k →
  ∀ (U : HermitianLattice (cyclotomicFixedField K generators) (Fin r) ℂ)
    (basis : Basis (Fin N) ℤ (U.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin r) (Fin r) (cyclotomicFixedField K generators)),
    U.rank = r → (∀ v, U.metric.gram v = G.map v) →
  ∀ κ : ℕ,
    let data := smoothTotientInput root generators U basis G
    solves program κ data
      (conductorCost m * (1 + (κ : ℝ) + bitSize data) ^ e)
      (IsFiltrationInBasis U basis)

abbrev SolvesCyclotomicFiltration :=
  SolvesCyclotomicFiltrationWith SolvesWithZeroError

/-- The smooth-totient filtration statement for arbitrary cyclotomic subfields, in the
bounded zero-error program model. The budget bounds both time and qubit use. -/
def SmoothTotientFiltration : Prop :=
  ∃ (program : Crypto.Prog Empty Empty) (e : ℕ),
    ∀ (k : ℕ) (A c : ℝ), 1 ≤ k → 0 ≤ A → 1 ≤ c →
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ SolvesCyclotomicFiltration program e k
      (fun m => c * Real.log (2 * (m : ℝ)) ^ A)
      (fun m => Real.exp (C * Real.log (2 * (m : ℝ)) ^ d))

/-- The explicit smoothness-dependent bound in the general-conductor proof. -/
def SmoothTotientFiltrationExplicitWith
    (solves : Crypto.Prog Empty Empty → ℕ → SmoothTotientInput → ℝ →
      (List (List (List ℤ)) → Prop) → Prop) : Prop :=
  ∃ (program : Crypto.Prog Empty Empty) (e : ℕ),
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ b : ℕ, 2 ≤ b → SolvesCyclotomicFiltrationWith solves program e k
        (fun _ => b)
        (fun m => Real.exp (C * ((b : ℝ) ^ 2 * Real.log (2 * (m : ℝ)) + (b : ℝ) ^ 4) ^ 2))

abbrev SmoothTotientFiltrationExplicit :=
  SmoothTotientFiltrationExplicitWith SolvesWithZeroError

/-- The explicit bound also controls the output width for use as a subroutine. -/
abbrev SmoothTotientFiltrationExplicitWithin :=
  SmoothTotientFiltrationExplicitWith SolvesWithin

/-- Intrinsic version of the explicit filtration bound. Smoothness is a
condition on the represented field degree, independently of the ambient totient.
The conductor may be any supplied cyclotomic index at least two. -/
def SmoothDegreeFiltrationExplicitWith
    (solves : Crypto.Prog Empty Empty → ℕ → SmoothTotientInput → ℝ →
      (List (List (List ℤ)) → Prop) → Prop) : Prop :=
  ∃ (program : Crypto.Prog Empty Empty) (e : ℕ),
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ b : ℕ, 2 ≤ b →
      ∀ (m : ℕ) [NeZero m], 2 ≤ m →
      ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
        (ζ : K) (root : IsPrimitiveRoot ζ m) (generators : List (ZMod m)ˣ),
        DegreeSmooth (finrank ℚ (cyclotomicFixedField K generators)) b →
      ∀ r N : ℕ, 1 ≤ r → r ≤ k →
      ∀ (U : HermitianLattice (cyclotomicFixedField K generators) (Fin r) ℂ)
        (basis : Basis (Fin N) ℤ (U.carrierModule.restrictScalars ℤ))
        (G : Matrix (Fin r) (Fin r) (cyclotomicFixedField K generators)),
        U.rank = r → (∀ v, U.metric.gram v = G.map v) →
      ∀ κ : ℕ,
        let data := smoothTotientInput root generators U basis G
        solves program κ data
          (Real.exp (C * ((b : ℝ)^2 * Real.log (2*(m : ℝ)) + (b : ℝ)^4)^2) *
            (1 + (κ : ℝ) + bitSize data)^e)
          (IsFiltrationInBasis U basis)

abbrev SmoothDegreeFiltrationExplicit :=
  SmoothDegreeFiltrationExplicitWith SolvesWithZeroError

abbrev SmoothDegreeFiltrationExplicitWithin :=
  SmoothDegreeFiltrationExplicitWith SolvesWithin

end PrimeFiltration
