import PrimeFiltration.Periods
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import QL.NumberField.Dedekind.Primes
import QL.Num.ZMod.Order

namespace PrimeFiltration

open NumberField Ideal IsCyclotomicExtension QL

variable {p : ℕ} [hp : Fact p.Prime] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

private theorem primeCyclotomic_primesOver (l : ℕ) [hl : Fact l.Prime] :
    (primesOf (𝓞 K) l : Set (Ideal (𝓞 K))) = (span {(l : ℤ)}).primesOver (𝓞 K) := by
  ext P
  constructor
  · intro h
    exact ⟨((mem_primesOf hl.out.one_le).1 h).1, liesOver_of_mem_primesOf hl.out h⟩
  · rintro ⟨h,hOver⟩
    have : P.LiesOver (span {(l : ℤ)}) := hOver
    refine (mem_primesOf hl.out.one_le).2 ⟨h, ?_⟩
    have incl := (liesOver_iff_dvd_map h.ne_top).1 hOver
    simpa only [map_span, Set.image_singleton, map_natCast] using incl

private theorem primeCyclotomic_primes_count_mul (l : ℕ) [Fact l.Prime] :
    (primesOf (𝓞 K) l).card * ((span {(l : ℤ)}).ramificationIdxIn (𝓞 K) *
      (span {(l : ℤ)}).inertiaDegIn (𝓞 K)) = p-1 := by
  classical
  let : IsGalois ℚ K := isGalois {p} ℚ K
  rw [← Set.ncard_coe_finset, primeCyclotomic_primesOver K,
    ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn _ _ Gal(K/ℚ),
    IsGalois.card_aut_eq_finrank, Rat.finrank p K, Nat.totient_prime hp.out]

/-- There is one prime over the conductor in the full prime cyclotomic field. -/
theorem primeCyclotomic_ramified_count :
    (primesOf (𝓞 K) p).card = 1 := by
  have count := primeCyclotomic_primes_count_mul (p := p) K p
  rw [Rat.ramificationIdxIn_eq_of_prime p K, Rat.inertiaDegIn_eq_of_prime p K, mul_one] at count
  exact Nat.eq_of_mul_eq_mul_right (by have := hp.out.two_le; omega) (count.trans (one_mul _).symm)

theorem primeCyclotomic_ramified_norm {P : Ideal (𝓞 K)} (hP : P ∈ primesOf (𝓞 K) p) :
    absNorm P = p := by
  let : P.IsPrime := ((mem_primesOf hp.out.one_le).1 hP).1
  let : P.LiesOver (span {(p : ℤ)}) := liesOver_of_mem_primesOf hp.out hP
  let : IsGalois ℚ K := isGalois {p} ℚ K
  rw [← Ideal.pow_inertiaDeg p P,
    ← Ideal.inertiaDegIn_eq_inertiaDeg (span {(p : ℤ)}) P Gal(K/ℚ),
    Rat.inertiaDegIn_eq_of_prime p K, pow_one]

/-- Every prime above an unramified rational prime has residue size
`l ^ orderOf (l : ZMod p)`. -/
theorem primeCyclotomic_unramified_norm {l : ℕ} [hl : Fact l.Prime] (ne : l ≠ p)
    {P : Ideal (𝓞 K)} (hP : P ∈ primesOf (𝓞 K) l) :
    absNorm P = l ^ orderOf (l : ZMod p) := by
  let : P.IsPrime := ((mem_primesOf hl.out.one_le).1 hP).1
  let : P.LiesOver (span {(l : ℤ)}) := liesOver_of_mem_primesOf hl.out hP
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have nd : ¬ l ∣ p := fun d => ne ((Nat.prime_dvd_prime_iff_eq hl.out hp.out).1 d)
  rw [← Ideal.pow_inertiaDeg l P,
    Rat.inertiaDeg_eq_of_not_dvd l K P nd]

theorem primeCyclotomic_unramified_count_le {l : ℕ} [hl : Fact l.Prime] (ne : l ≠ p) :
    (primesOf (𝓞 K) l).card ≤ p-1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have nd : ¬ l ∣ p := fun d => ne ((Nat.prime_dvd_prime_iff_eq hl.out hp.out).1 d)
  have f := ZMod.orderOf_natCast_pos (hl.out.coprime_iff_not_dvd.2 nd)
  have count := primeCyclotomic_primes_count_mul (p := p) K l
  rw [Rat.ramificationIdxIn_eq_of_not_dvd l K nd, Rat.inertiaDegIn_eq_of_not_dvd l K nd, one_mul] at count
  exact (Nat.le_mul_of_pos_right _ f).trans_eq count

end PrimeFiltration
