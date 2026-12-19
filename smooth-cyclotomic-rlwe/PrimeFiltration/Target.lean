import PaperDefs.P01.PartThree
import PrimeFiltration.Periods

/-! Specification of the period-presentation filtration target in the
quantum-program model (`QL.P01`). -/

namespace PrimeFiltration

open QL QL.P01

/-- Supply the program with the ordered exponent sets defining its input basis.
All values in this field description are ordinary integers in the input string. -/
def writeCells {p n : ℕ} (A : Fin n → Finset (ZMod p)) : List (List ℕ) :=
  List.ofFn fun i => ((A i).image ZMod.val).sort (· ≤ ·)

/-- The input basis consists of Gaussian periods for all the cosets of one
subgroup. Its rational basis property is in the type of `θ`. -/
def IsPeriodPresentation {p n : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (ζ : K) (F : IntermediateField ℚ K)
    (θ : Module.Basis (Fin n) ℚ F) (A : Fin n → Finset (ZMod p)) : Prop :=
  (∃ H : Subgroup (ZMod p)ˣ, ∀ i, ∃ r : (ZMod p)ˣ, ∀ a,
    a ∈ A i ↔ ∃ h : H, a = (r : ZMod p) * ((h : (ZMod p)ˣ) : ZMod p)) ∧
  (∀ a : ZMod p, a ≠ 0 → ∃! i, a ∈ A i) ∧
  (∀ i, (A i).image (fun a => -a) = A i) ∧
  (∀ i, (θ i : K) = period ζ (A i))

/-- The dyadic basis interface cannot be supplied by the real periods, even
if their number is a power of two. The first cosine basis element is 1;
each period's full-field trace is nonpositive. This says nothing about a
different basis of the same field. -/
theorem periodPresentation_not_cosine {p n : ℕ} [hp : Fact p.Prime] [NeZero n]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hz : IsPrimitiveRoot ζ p) {F : IntermediateField ℚ K}
    {θ : Module.Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    (pres : IsPeriodPresentation ζ F θ A) : ¬ IsCosineBasis θ := by
  rintro ⟨σ, z, _, values⟩
  have first : θ 0 = 1 := σ.injective (by simpa using values 0)
  obtain ⟨⟨H, cosets⟩, _, _, lifts⟩ := pres
  obtain ⟨r, hr⟩ := cosets 0
  have excludes : 0 ∉ A 0 := by
    intro mem
    obtain ⟨h, eq⟩ := (hr 0).mp mem
    exact (mul_ne_zero r.ne_zero (h : (ZMod p)ˣ).ne_zero) eq.symm
  have one : period ζ (A 0) = 1 := by rw [← lifts, first]; rfl
  have trace := tracePeriodNonzeroExponents hz (A 0) excludes
  rw [one, ← map_one (algebraMap ℚ K), Algebra.trace_algebraMap,
    IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp.out] at trace
  have positive : (0 : ℚ) < (p - 1 : ℕ) := by
    exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt
  simp only [nsmul_eq_mul, mul_one] at trace
  linarith [show (0 : ℚ) ≤ (A 0).card by positivity]

/-- Bounded, zero-error trial form of the fixed-rank filtration target.
`SolvesWithZeroError` requires a good answer with probability at least 1/2
and allows an explicit failure. Repeating such bounded trials gives expected
time within a constant factor. One program must serve all ranks and primes.
Each field must admit a presentation; it cannot be omitted by an empty premise. -/
def SmoothPrimeFiltration : Prop :=
  ∃ (program : Crypto.Prog Empty Empty) (precisionExponent : ℕ), ∀ k : ℕ, ∃ C : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
    ∀ (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
      (ζ : K), IsPrimitiveRoot ζ p →
    ∀ (F : IntermediateField ℚ K),
      (∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v) →
    ∃ (n : ℕ) (θ : Module.Basis (Fin n) ℚ F) (A : Fin n → Finset (ZMod p)),
      IsPeriodPresentation ζ F θ A ∧
      ∀ (δ b : ℕ), 1 ≤ δ → δ ≤ k → 2 ≤ b →
        (∀ q : ℕ, q.Prime → q ∣ (p - 1) / 2 → q ≤ b) →
      ∀ (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ)),
        U.rank = δ → IsEncodingOf θ x U →
      ∀ κ : ℕ,
        let data := (p, n, δ, writeCells A, x)
        let S := (b : ℝ) ^ 2 * Real.log (2 * p) + (b : ℝ) ^ 4
        SolvesWithZeroError program κ data
          (Real.exp (C * S ^ 2) * (1 + (κ : ℝ) + bitSize data) ^ precisionExponent)
          (IsFiltrationOver θ x U)

end PrimeFiltration
