import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

namespace PrimeFiltration

open NumberField Module Polynomial

variable {p a : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] {ζ : K}

omit [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] in
/-- The sum of the powers in a fiber of reduction modulo the preceding
prime-power level vanishes, in the ring of integers itself. -/
theorem primePower_sum_fiber (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (i : ℕ) :
    ∑ j : Fin p, root.toInteger ^ (i + (j : ℕ) * p ^ a) = 0 := by
  apply RingOfIntegers.coe_injective
  simp only [map_sum, map_pow, map_zero]
  change (∑ j : Fin p, ζ ^ (i + (j : ℕ) * p ^ a)) = 0
  have eval : (cyclotomic (p ^ (a + 1)) K).IsRoot ζ := Polynomial.isRoot_cyclotomic_iff.2 root
  rw [Polynomial.IsRoot, Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out] at eval
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X] at eval
  change (∑ j ∈ Finset.range p, (ζ ^ p ^ a) ^ j) = 0 at eval
  simp only [pow_add, Nat.mul_comm _ (p ^ a), pow_mul]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range, eval, mul_zero]

/-- Removing any one power from each fiber still leaves a spanning set
for the cyclotomic integer ring over the integers. -/
theorem primePower_retainedPowers_span (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (removed : Fin (p ^ a) → Fin p) :
    Submodule.span ℤ (Set.range fun ij : Σ i, {j : Fin p // j ≠ removed i} =>
      root.toInteger ^ ((ij.1 : ℕ) + (ij.2.1 : ℕ) * p ^ a)) = ⊤ := by
  classical
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let B := root.integralPowerBasis
  let S := Submodule.span ℤ (Set.range fun ij : Σ i, {j : Fin p // j ≠ removed i} =>
    root.toInteger ^ ((ij.1 : ℕ) + (ij.2.1 : ℕ) * p ^ a))
  have mem (i : Fin (p ^ a)) (j : Fin p) :
      root.toInteger ^ ((i : ℕ) + (j : ℕ) * p ^ a) ∈ S := by
    by_cases h : j = removed i
    · subst j
      have eq := primePower_sum_fiber (p := p) (a := a) root i.val
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (removed i)), add_eq_zero_iff_eq_neg] at eq
      rw [← neg_neg (root.toInteger ^ _), ← eq]
      exact S.neg_mem (S.sum_mem fun j hj =>
        Submodule.subset_span ⟨⟨i, ⟨j, Finset.ne_of_mem_erase hj⟩⟩, rfl⟩)
    · exact Submodule.subset_span ⟨⟨i, ⟨j, h⟩⟩, rfl⟩
  have dim : B.dim = p ^ a * (p - 1) := by
    exact root.integralPowerBasis_dim.trans (Nat.totient_prime_pow_succ hp.out a)
  change S = ⊤
  apply le_antisymm le_top
  calc
    ⊤ = Submodule.span ℤ (Set.range B.basis) := B.basis.span_eq.symm
    _ ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      have rpos : 0 < p ^ a := pow_pos hp.out.pos _
      have ht : t.val < p ^ a * (p - 1) := dim ▸ t.isLt
      have bound : t.val / p ^ a < p := by
        apply (Nat.div_lt_iff_lt_mul rpos).2
        calc
          t.val < p ^ a * (p - 1) := ht
          _ ≤ p ^ a * p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          _ = p * p ^ a := Nat.mul_comm _ _
      rw [B.basis_eq_pow, show B.gen = root.toInteger from root.integralPowerBasis_gen]
      change root.toInteger ^ t.val ∈ S
      have split := Nat.mod_add_div t.val (p ^ a)
      have got := mem ⟨t.val % p ^ a, Nat.mod_lt _ rpos⟩ ⟨t.val / p ^ a, bound⟩
      simpa only [Nat.mul_comm (t.val / p ^ a), split, Fin.val_mk] using got

/-- Any choice of one deleted exponent per fiber gives an integral basis
of the full cyclotomic field. Equivariant choices can therefore be used
to take orbit sums in a fixed field. -/
theorem primePower_exists_retainedBasis (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (removed : Fin (p ^ a) → Fin p) :
    ∃ B : Basis (Σ i, {j : Fin p // j ≠ removed i}) ℤ (𝓞 K),
      ∀ ij, B ij = root.toInteger ^ ((ij.1 : ℕ) + (ij.2.1 : ℕ) * p ^ a) := by
  classical
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have card (i : Fin (p ^ a)) : Fintype.card {j : Fin p // j ≠ removed i} = p - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  have eq : Fintype.card (Σ i, {j : Fin p // j ≠ removed i}) = finrank ℤ (𝓞 K) := by
    rw [Fintype.card_sigma, finrank_eq_card_basis root.integralPowerBasis.basis,
      Fintype.card_fin, root.integralPowerBasis_dim, Nat.totient_prime_pow_succ hp.out a]
    simp [card]
  let v := fun ij : Σ i, {j : Fin p // j ≠ removed i} =>
    root.toInteger ^ ((ij.1 : ℕ) + (ij.2.1 : ℕ) * p ^ a)
  let h := (primePower_retainedPowers_span root removed).ge
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v h eq, ?_⟩
  intro ij
  change (basisOfTopLeSpanOfCardEqFinrank v h eq) ij = v ij
  simp

end PrimeFiltration
