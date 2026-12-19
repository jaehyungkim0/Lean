import PrimeFiltration.Target

namespace PrimeFiltration

open QL QL.P01 NumberField

/-- The ordered period cells describe an integral basis of the intermediate
field. Requiring the basis explicitly rules out vacuous presentation premises. -/
def IsPrimePowerPeriodPresentation {m n : ℕ} {K : Type} [Field K] [NumberField K]
    (ζ : K) (F : IntermediateField ℚ K) (θ : Module.Basis (Fin n) ℚ F)
    (cells : Fin n → Finset (ZMod m)) : Prop :=
  (∀ i, (θ i : K) = period ζ (cells i)) ∧
    (∃ integralBasis : Module.Basis (Fin n) ℤ (𝓞 F),
      ∀ i, (integralBasis i : F) = θ i) ∧
    Pairwise (fun i j => Disjoint (cells i) (cells j))

/-- Every preceding-level fiber contains an exponent omitted from all cells. -/
def PrimePowerMissingFibers {p a n : ℕ}
    (cells : Fin n → Finset (ZMod (p ^ (a + 1)))) : Prop :=
  let f := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
  ∀ x, ∃ y, f x = f y ∧ ∀ i, y ∉ cells i

/-- Bounded zero-error exact filtration for odd prime-power conductor.
The exponent of the written input length is absolute. The constant in
the conductor factor may depend on the rank cap and on the base prime. -/
def OddPrimePowerFiltration : Prop :=
  ∃ (program : Crypto.Prog Empty Empty) (precisionExponent : ℕ),
    ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∀ k : ℕ, ∃ C : ℕ,
      ∀ (a : ℕ) (K : Type) [Field K] [NumberField K]
        [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
        (ζ : K), IsPrimitiveRoot ζ (p ^ (a + 1)) →
      ∀ (F : IntermediateField ℚ K) [IsTotallyReal F],
      ∃ (n : ℕ) (θ : Module.Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1)))),
        IsPrimePowerPeriodPresentation ζ F θ cells ∧
        ∀ (δ : ℕ), δ ≤ k →
        ∀ (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ)),
          U.rank = δ → IsEncodingOf θ x U →
        ∀ κ : ℕ,
          let m := p ^ (a + 1)
          let data := (p, m, n, δ, writeCells cells, x)
          SolvesWithZeroError program κ data
            (Real.exp (C * Real.log (2 * m) ^ 2) *
              (1 + (κ : ℝ) + bitSize data) ^ precisionExponent)
            (IsFiltrationOver θ x U)

end PrimeFiltration
