import PrimeFiltration.SmoothTotientTarget

namespace SubexponentialFiltration

open Crypto QL QL.P01 PrimeFiltration Module

/-- Separate bounds on the running time and simultaneous qubit use of the encoded computation. -/
def SolvesFiltrationWith (program : Prog Empty Empty) (κ : ℕ)
    (data : SmoothTotientInput) (steps qubits : ℝ)
    (good : List (List (List ℤ)) → Prop) : Prop :=
  ∀ raw, Gives κ raw data →
    ∃ width, Within program [κ] raw steps qubits fun probability : (BitVec width → Prop) → ℝ =>
      let Correct r := ∃ y, good y ∧ Says r y
      probability (fun r => r = 0 ∨ Correct r) = 1 ∧ (2 : ℝ) / 3 ≤ probability Correct

/-- The encoded filtration guarantee for a single fixed rank cap. -/
def ExactCanonicalFiltrationAt (k : ℕ) : Prop :=
    ∃ (program : Prog Empty Empty) (e : ℕ) (C : ℝ), 0 < C ∧
    ∀ (M : ℕ) [NeZero M], 3 ≤ M →
    ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
      (ζ : K) (root : IsPrimitiveRoot ζ M) (generators : List (ZMod M)ˣ) (r N : ℕ),
    1 ≤ r → r ≤ k →
    ∀ (U : HermitianLattice (cyclotomicFixedField K generators) (Fin r) ℂ)
      (basis : Basis (Fin N) ℤ (U.carrierModule.restrictScalars ℤ))
      (G : Matrix (Fin r) (Fin r) (cyclotomicFixedField K generators)),
    U.rank = r → (∀ v, U.metric.gram v = G.map v) →
    ∀ κ : ℕ,
      let n : ℝ := M.totient
      let B : ℝ := 64 * κ
      SolvesFiltrationWith program κ (smoothTotientInput root generators U basis G)
        (Real.exp (C * Real.sqrt (n * Real.log (2 * n))) * (1 + B) ^ e)
        (Real.exp (C * Real.log (2 * n) ^ 2) * (1 + B) ^ e)
        (IsFiltrationInBasis U basis)

/-- Theorem 2, using the prior project's ambient power-basis input format and
integer coordinate output format. The supplied encoding uses 64-bit words. -/
def ExactCanonicalFiltration : Prop :=
  ∀ k : ℕ, 1 ≤ k → ExactCanonicalFiltrationAt k

end SubexponentialFiltration
