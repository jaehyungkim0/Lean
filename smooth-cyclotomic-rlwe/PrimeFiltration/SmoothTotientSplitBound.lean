import PrimeFiltration.SmoothTotientSplitSearch
import PrimeFiltration.PeriodModificationMatrices
import Development.AutomorphicArithmetic.ThetaCorrespondence.Linnik

namespace PrimeFiltration

open NumberField

/-- A single polynomial conductor budget finds the least split prime, uniformly
for all conductors and hence simultaneously for every intermediate field. -/
theorem cyclotomic_splitPrime_polynomial :
    ∃ D : ℕ, ∀ (m : ℕ) [NeZero m], 2 ≤ m → leastCyclotomicSplitPrime m ≤ m ^ D := by
  obtain ⟨C, L, hC, _, estimate⟩ :=
    GlobalTheory.Published.linnik_iff_exists_prime.mp UpperTheory.Lit.linnik
  obtain ⟨c, d, search, _⟩ := boundedSplitPrime_of_progression_estimate hC.le
    (fun m hm => estimate 1 m le_rfl (by omega) (by simp))
  refine ⟨c + d, fun m _ hm => ?_⟩
  have found := search m hm
  rw [boundedSplitPrime_correct] at found
  split at found
  next bound =>
    rw [pow_add]
    exact bound.trans (Nat.mul_le_mul_right _ (c.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm _)))
  next => contradiction

/-- The conductor alone supplies the search budget, with the complexity measured
in the unary conductor and the answer equal to the first split prime. -/
theorem cyclotomic_splitPrime_poly {Γ : QL.Ctx} {m : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    (hm : QL.PolyU Γ m) (large : ∀ i, 2 ≤ m i) :
    QL.Poly Γ fun i => leastCyclotomicSplitPrime (m i) := by
  obtain ⟨d, bound⟩ := cyclotomic_splitPrime_polynomial
  have h := boundedSplitPrime_poly hm.toPoly (hm.un_pow d)
  apply (h.option_getD (QL.Poly.const 0)).congr
  intro i
  simp [boundedSplitPrime_correct, bound (m i) (large i)]

/-- The least split prime produces a residue field of polynomially bounded size in
every subfield, with the same exponent for all conductors and subfields. -/
theorem cyclotomic_subfield_splitPrime_bound :
    ∃ D : ℕ, ∀ (m : ℕ) [NeZero m], 2 ≤ m →
      ∀ {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
        {ζ : K}, IsPrimitiveRoot ζ m → ∀ F : IntermediateField ℚ K,
        ∃ I : Ideal (𝓞 F), I.IsMaximal ∧ Nat.card (𝓞 F ⧸ I) = leastCyclotomicSplitPrime m ∧
          Nat.card (𝓞 F ⧸ I) ≤ m ^ D := by
  obtain ⟨D, bound⟩ := cyclotomic_splitPrime_polynomial
  refine ⟨D, fun m _ hm K _ _ _ ζ root F => ?_⟩
  obtain ⟨prime, split⟩ := leastCyclotomicSplitPrime_spec m
  let : Fact (leastCyclotomicSplitPrime m).Prime := ⟨prime⟩
  obtain ⟨I, maximal, card⟩ := cyclotomic_exists_residuePrime root F split
  exact ⟨I, maximal, card, card.trans_le (bound m hm)⟩

/-- Exhaustive square-matrix enumeration at the split prime is polynomial in the
unary conductor for each fixed rank bound. All residue subspaces have representatives
in this list by periodRowSubspace_surjective. -/
theorem cyclotomic_modificationMatrices_poly {Γ : QL.Ctx} {m r : Γ.ι → ℕ}
    [∀ i, NeZero (m i)]
    (hm : QL.PolyU Γ m) (large : ∀ i, 2 ≤ m i) (hr : QL.PolyU Γ r)
    (k : ℕ) (rk : ∀ i, r i ≤ k) :
    QL.Poly Γ fun i => OneField.periodModificationMatrices (leastCyclotomicSplitPrime (m i)) (r i) := by
  obtain ⟨D, bound⟩ := cyclotomic_splitPrime_polynomial
  have hp := QL.PolyU.of_bd (cyclotomic_splitPrime_poly hm large)
    ((hm.un_pow D).bd.of_le fun i => bound (m i) (large i))
  apply OneField.periodModificationMatrices_poly hp hr
  apply (hp.un_pow (k*k)).bd.of_le
  intro i
  exact Nat.pow_le_pow_right (leastCyclotomicSplitPrime_spec (m i)).1.pos (Nat.mul_le_mul (rk i) (rk i))

end PrimeFiltration
