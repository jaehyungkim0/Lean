import PrimeFiltration.PeriodExactCriteria
import PrimeFiltration.PrimePowerTarget
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

namespace PrimeFiltration

open NumberField Module Real QL QL.P01 QL.Approx

variable {p a : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] {ζ : K}

private noncomputable def fullPrimePowerResidue
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) : 𝓞 K →+* ZMod p := by
  let I : Ideal (𝓞 K) := Ideal.span {root.toInteger - 1}
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have card : Nat.card (𝓞 K ⧸ I) = p :=
    IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one p a root
  let : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero (card.trans_ne (NeZero.ne p))
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  let : I.IsPrime := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one p a root
  exact (ZMod.ringEquivOfPrime (𝓞 K ⧸ I) (Fact.out : p.Prime)
    (Nat.card_eq_fintype_card.symm.trans card)).symm.toRingHom.comp (Ideal.Quotient.mk I)

private theorem fullPrimePowerResidue_generator (root : IsPrimitiveRoot ζ (p ^ (a + 1))) :
    fullPrimePowerResidue root root.toInteger = 1 := by
  rw [← sub_eq_zero, ← map_one (fullPrimePowerResidue root), ← map_sub]
  let I : Ideal (𝓞 K) := Ideal.span {root.toInteger - 1}
  have zero : Ideal.Quotient.mk I (root.toInteger - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  simp [fullPrimePowerResidue, I, zero]

/-- Reduction modulo the prime over the conductor prime, restricted to the
ring of integers of an arbitrary intermediate field. -/
noncomputable def primePowerResidueMap (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) : 𝓞 F →+* ZMod p :=
  (fullPrimePowerResidue root).comp (RingOfIntegers.mapRingHom F.val.toRingHom)

theorem primePowerResidueMap_surjective (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) : Function.Surjective (primePowerResidueMap root F) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro x
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective x
  exact ⟨n, (map_natCast (primePowerResidueMap root F) n).trans hn⟩

/-- Every retained exponent has residue one before summation, including
periods lifted from a smaller conductor. -/
theorem primePowerResidueMap_period (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) (s : Finset (ZMod (p ^ (a + 1)))) (x : 𝓞 F)
    (hx : ((x : F) : K) = period ζ s) :
    primePowerResidueMap root F x = (s.card : ZMod p) := by
  let incl := RingOfIntegers.mapRingHom F.val.toRingHom
  have eq : incl x = ∑ j ∈ s, root.toInteger ^ j.val := by
    apply RingOfIntegers.coe_injective
    rw [map_sum]
    simp only [map_pow]
    exact hx
  change fullPrimePowerResidue root (incl x) = _
  rw [eq, map_sum]
  simp [fullPrimePowerResidue_generator]

noncomputable def primePowerResiduePrime (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) : Ideal (𝓞 F) :=
  RingHom.ker (primePowerResidueMap root F)

theorem primePowerResiduePrime_isMaximal (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) : (primePowerResiduePrime root F).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (primePowerResidueMap_surjective root F)

theorem primePowerResiduePrime_card (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) : Nat.card (𝓞 F ⧸ primePowerResiduePrime root F) = p := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact (Nat.card_congr ((primePowerResidueMap root F).quotientKerEquivOfSurjective
    (primePowerResidueMap_surjective root F)).toEquiv).trans
    (Nat.card_eq_fintype_card.trans (ZMod.card p))

/-- The polygon accuracy used for prime-conductor reconstruction also
suffices at every odd prime-power conductor. -/
theorem primePowerExactTolerance_lt (hp : 2 < p)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K) :
    (3 / 16 : ℝ) * (OneField.periodExactTolerance (finrank ℚ F) : ℚ) <
      varpi (primePowerResiduePrime root F) / 2 := by
  have lp : (1 : ℝ) < log p := by
    have p3 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
    exact (lt_log_iff_exp_lt (by positivity)).2 (exp_one_lt_three.trans_le p3)
  have hn : (0 : ℝ) < finrank ℚ F := by exact_mod_cast (finrank_pos : 0 < finrank ℚ F)
  unfold varpi OneField.periodExactTolerance
  rw [primePowerResiduePrime_card]
  push_cast
  field_simp [hn.ne']
  linarith

/-- Every exact filtration term is recovered among the candidates from
polygon approximations to the elementary modifications. -/
theorem primePowerExact_isCandidate {n : ℕ} (hp : 2 < p)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    [IsTotallyReal F] (U : HermitianLattice F (Fin n)) :
    let q := primePowerResiduePrime root F
    ∀ (chains : ∀ S, Finset (U.modif q S).Saturated),
      (∀ S, S ≠ ⊥ → S ≠ ⊤ → ⊥ ∈ chains S ∧ ⊤ ∈ chains S ∧
        ∀ g ≤ U.rank,
          (U.modif q S).polygon g ≤ (U.modif q S).polygonOf (chains S) g +
            (3 / 16 : ℝ) * (OneField.periodExactTolerance (finrank ℚ F) : ℚ)) →
      ∀ Y : U.Saturated, U.IsTerm Y → U.IsCandidate q chains Y := by
  intro q chains precision Y term
  let : q.IsMaximal := primePowerResiduePrime_isMaximal root F
  have nonneg : 0 ≤ (3 / 16 : ℝ) *
      (OneField.periodExactTolerance (finrank ℚ F) : ℚ) := by
    unfold OneField.periodExactTolerance
    positivity
  exact HermitianLattice.IsTerm.isCandidate nonneg (primePowerExactTolerance_lt hp root F)
    precision term

/-- An explicit generating family for the residue kernel. Its integral
basis vectors are corrected by subtracting their ordinary residues
times one, and one extra generator is the base prime. -/
theorem primePowerResiduePrime_span {n : ℕ}
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    (b : Basis (Fin n) ℤ (𝓞 F)) (counts : Fin n → ℕ)
    (residue : ∀ i, primePowerResidueMap root F (b i) = (counts i : ZMod p)) :
    (primePowerResiduePrime root F).restrictScalars ℤ =
      Submodule.span ℤ (Set.range (Sum.elim (fun i => b i - (counts i : 𝓞 F))
        (fun _ : Unit => (p : 𝓞 F)))) := by
  classical
  let ρ := primePowerResidueMap root F
  let v := fun i => b i - (counts i : 𝓞 F)
  let S := Submodule.span ℤ (Set.range (Sum.elim v (fun _ : Unit => (p : 𝓞 F))))
  have vS (i : Fin n) : v i ∈ S := Submodule.subset_span ⟨.inl i, rfl⟩
  have pS : (p : 𝓞 F) ∈ S := Submodule.subset_span ⟨.inr (), rfl⟩
  change (primePowerResiduePrime root F).restrictScalars ℤ = S
  apply le_antisymm
  · intro x hx
    let c := b.repr x
    let t : ℤ := ∑ i, c i * (counts i : ℤ)
    have expansion : x = ∑ i : Fin n, c i • b i := (b.sum_repr x).symm
    have ht : (t : ZMod p) = ρ x := by
      rw [expansion, map_sum]
      simp [t, zsmul_eq_mul, show ∀ i, ρ (b i) = _ from residue]
    have zero : (t : ZMod p) = 0 := ht.trans hx
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).1 zero
    have decomp : x = (∑ i : Fin n, c i • v i) + k • (p : 𝓞 F) := by
      simp only [v, smul_sub, Finset.sum_sub_distrib, ← expansion]
      have hsum : (∑ i : Fin n, c i • (counts i : 𝓞 F)) = (t : 𝓞 F) := by
        simp [t, Int.cast_sum, Int.cast_mul, zsmul_eq_mul]
      rw [hsum, hk, Int.cast_mul, Int.cast_natCast, zsmul_eq_mul, mul_comm (k : 𝓞 F)]
      abel
    rw [decomp]
    exact S.add_mem (S.sum_mem fun i _ => S.smul_mem _ (vS i)) (S.smul_mem _ pS)
  · apply Submodule.span_le.2
    rintro x ⟨j, rfl⟩
    cases j with
    | inl i =>
      change ρ (b i - (counts i : 𝓞 F)) = 0
      rw [map_sub, map_natCast, residue, sub_self]
    | inr u =>
      change ρ (p : 𝓞 F) = 0
      rw [map_natCast, ZMod.natCast_self]

end PrimeFiltration
