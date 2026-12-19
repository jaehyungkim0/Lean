import PrimeFiltration.PrimePowerResidue
import Mathlib.NumberTheory.PrimesCongruentOne

namespace PrimeFiltration

open NumberField Polynomial QL QL.P01 QL.Approx

theorem exists_splitPrimitiveRoot {m p : ℕ} [NeZero m] [hp : Fact p.Prime]
    (split : m ∣ p-1) : ∃ α : ZMod p, IsPrimitiveRoot α m := by
  have pos := hp.out.one_lt
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at hu
  have gen : IsPrimitiveRoot (u : ZMod p) (p-1) :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_units.trans hu)
  obtain ⟨d, hd⟩ := split
  have dpos : 0 < d := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hd; omega
  have primitive : IsPrimitiveRoot ((u : ZMod p)^d) m := by
    have h := gen.pow_of_dvd dpos.ne' (hd ▸ dvd_mul_left d m)
    simpa [hd, Nat.mul_div_cancel _ dpos] using h
  exact ⟨_, primitive⟩

/-- Evaluation of integral ambient power-basis coordinates at the chosen split root. -/
noncomputable def splitResidueHom {m p : ℕ} [NeZero m] [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m)
    (split : m ∣ p-1) {α : ZMod p} (primitive : IsPrimitiveRoot α m) :
    𝓞 K →ₐ[ℤ] ZMod p := by
  classical
  have pos := hp.out.one_lt
  have small : m < p := by have := Nat.le_of_dvd (by omega : 0 < p-1) split; omega
  let : NeZero (m : ZMod p) := ⟨by
    intro h
    have := (ZMod.natCast_eq_zero_iff m p).1 h
    exact (Nat.not_dvd_of_pos_of_lt (NeZero.pos m) small) this⟩
  have zero : aeval α (minpoly ℤ root.integralPowerBasis.gen) = 0 := by
    rw [root.integralPowerBasis_gen,
      ← minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K) Subtype.val_injective root.toInteger]
    change aeval α (minpoly ℤ ζ) = 0
    rw [← cyclotomic_eq_minpoly root (NeZero.pos m),
      ← eval_map_algebraMap, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
    exact primitive
  exact root.integralPowerBasis.lift α zero

theorem splitResidueHom_root {m p : ℕ} [NeZero m] [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m)
    (split : m ∣ p-1) {α : ZMod p} (primitive : IsPrimitiveRoot α m) :
    splitResidueHom root split primitive root.toInteger = α := by
  rw [← root.integralPowerBasis_gen]
  unfold splitResidueHom
  apply PowerBasis.lift_gen

/-- A prime congruent to one modulo the conductor supplies an elementary modification
prime of the same norm in every intermediate field. -/
theorem cyclotomic_exists_residuePrime {m p : ℕ} [NeZero m] [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (F : IntermediateField ℚ K)
    (split : m ∣ p - 1) :
    ∃ I : Ideal (𝓞 F), I.IsMaximal ∧ Nat.card (𝓞 F ⧸ I) = p := by
  obtain ⟨α, primitive⟩ := exists_splitPrimitiveRoot split
  let f := (splitResidueHom root split primitive).toRingHom.comp
    (RingOfIntegers.mapRingHom F.val.toRingHom)
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective x
    exact ⟨n, (map_natCast f n).trans hn⟩
  exact ⟨RingHom.ker f, RingHom.ker_isMaximal_of_surjective f surj,
    (Nat.card_congr (f.quotientKerEquivOfSurjective surj).toEquiv).trans
      (Nat.card_eq_fintype_card.trans (ZMod.card p))⟩

/-- The prescribed polygon accuracy recovers each canonical vertex at a residue prime of known norm. -/
theorem residuePrime_isCandidate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    {𝕜 : Type} [RCLike 𝕜] [AllPlaces F 𝕜] {r : ℕ}
    (I : Ideal (𝓞 F)) [I.IsMaximal] (card : Nat.card (𝓞 F ⧸ I) = p)
    (U : HermitianLattice F (Fin r) 𝕜) (chains : ∀ S, Finset (U.modif I S).Saturated)
    (accuracy : ∀ S, S ≠ ⊥ → S ≠ ⊤ → ⊥ ∈ chains S ∧ ⊤ ∈ chains S ∧
      ∀ g ≤ U.rank, (U.modif I S).polygon g ≤ (U.modif I S).polygonOf (chains S) g +
        (3 / 16 : ℝ) * (OneField.periodExactTolerance (Module.finrank ℚ F) : ℚ))
    (Y : U.Saturated) (term : U.IsTerm Y) : U.IsCandidate I chains Y := by
  apply HermitianLattice.IsTerm.isCandidate _ _ accuracy term
  · unfold OneField.periodExactTolerance
    positivity
  · have lp : (1 / 2 : ℝ) < Real.log p :=
      (Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num)
        (by exact_mod_cast (Fact.out : p.Prime).two_le))).trans_le' (by norm_num)
    have hn : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ F)
    unfold varpi OneField.periodExactTolerance
    rw [card]
    push_cast
    field_simp [hn.ne']
    linarith

/-- With a split prime fixed, the prescribed precision recovers every canonical vertex
among the elementary-modification candidates at all archimedean places. -/
theorem cyclotomic_splitPrime_candidates {m p : ℕ} [NeZero m] [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (F : IntermediateField ℚ K)
    {𝕜 : Type} [RCLike 𝕜] [AllPlaces F 𝕜]
    (split : m ∣ p - 1) {r : ℕ} (U : HermitianLattice F (Fin r) 𝕜) :
    ∃ I : Ideal (𝓞 F), I.IsMaximal ∧ Nat.card (𝓞 F ⧸ I) = p ∧
      ∀ (chains : ∀ S, Finset (U.modif I S).Saturated),
        (∀ S, S ≠ ⊥ → S ≠ ⊤ → ⊥ ∈ chains S ∧ ⊤ ∈ chains S ∧
          ∀ g ≤ U.rank, (U.modif I S).polygon g ≤ (U.modif I S).polygonOf (chains S) g +
            (3 / 16 : ℝ) * (OneField.periodExactTolerance (Module.finrank ℚ F) : ℚ)) →
        ∀ Y : U.Saturated, U.IsTerm Y → U.IsCandidate I chains Y := by
  obtain ⟨I, maximal, card⟩ := cyclotomic_exists_residuePrime root F split
  let : I.IsMaximal := maximal
  refine ⟨I, maximal, card, ?_⟩
  exact residuePrime_isCandidate I card U

private theorem exists_splitPrime (m : ℕ) [NeZero m] : ∃ p : ℕ, p.Prime ∧ m ∣ p-1 := by
  obtain ⟨p, prime, _, cong⟩ := Nat.exists_prime_gt_modEq_one 1 (NeZero.ne m)
  exact ⟨p, prime, (Nat.modEq_iff_dvd' prime.one_lt.le).mp cong.symm⟩

/-- The first split prime in increasing numerical order. -/
def leastCyclotomicSplitPrime (m : ℕ) [NeZero m] : ℕ := Nat.find (exists_splitPrime m)

theorem leastCyclotomicSplitPrime_spec (m : ℕ) [NeZero m] :
    (leastCyclotomicSplitPrime m).Prime ∧ m ∣ leastCyclotomicSplitPrime m - 1 :=
  Nat.find_spec (exists_splitPrime m)

instance (m : ℕ) [NeZero m] : NeZero (leastCyclotomicSplitPrime m) :=
  ⟨(leastCyclotomicSplitPrime_spec m).1.ne_zero⟩

theorem leastCyclotomicSplitPrime_le {m p : ℕ} [NeZero m] (prime : p.Prime)
    (split : m ∣ p-1) : leastCyclotomicSplitPrime m ≤ p :=
  Nat.find_min' (exists_splitPrime m) ⟨prime, split⟩

/-- Exact upper-hull reconstruction at the first split prime, in every subfield,
for a Hermitian lattice of any rank. The candidate list may include extra submodules. -/
theorem cyclotomic_subfield_exactHull {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (F : IntermediateField ℚ K)
    {r : ℕ} (U : HermitianLattice F (Fin r) ℂ) :
    ∃ I : Ideal (𝓞 F), I.IsMaximal ∧ Nat.card (𝓞 F ⧸ I) = leastCyclotomicSplitPrime m ∧
      ∀ (chains : ∀ S, Finset (U.modif I S).Saturated),
        (∀ S, S ≠ ⊥ → S ≠ ⊤ → ⊥ ∈ chains S ∧ ⊤ ∈ chains S ∧
          ∀ g ≤ U.rank, (U.modif I S).polygon g ≤ (U.modif I S).polygonOf (chains S) g +
            (3 / 16 : ℝ) * (OneField.periodExactTolerance (Module.finrank ℚ F) : ℚ)) →
        ∀ C : Finset U.Saturated, (∀ Y, U.IsCandidate I chains Y → Y ∈ C) →
        ∀ Y, U.IsTerm Y ↔ Y ∈ C ∧ U.degree.OnVertex C Y := by
  obtain ⟨prime, split⟩ := leastCyclotomicSplitPrime_spec m
  let : Fact (leastCyclotomicSplitPrime m).Prime := ⟨prime⟩
  obtain ⟨I, maximal, card, all⟩ :=
    cyclotomic_splitPrime_candidates (p := leastCyclotomicSplitPrime m) root F split U
  refine ⟨I, maximal, card, fun chains accurate C covers => ?_⟩
  have mem (Y : U.Saturated) (term : U.IsTerm Y) := covers Y (all chains accurate Y term)
  intro Y
  exact ⟨fun term => ⟨mem Y term, (U.degree.isTerm_iff_onVertex mem).mp term⟩,
    fun vertex => (U.degree.isTerm_iff_onVertex mem).mpr vertex.2⟩

end PrimeFiltration
