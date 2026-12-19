import PrimeFiltration.SmoothTotientResidue
import QL.Data.Basic.List

namespace PrimeFiltration

open QL

/-- Search in increasing order, with trial division for each candidate. -/
def boundedSplitPrime (m cap : ℕ) : Option ℕ :=
  (List.range (cap + 1)).find? fun p =>
    decide (2 ≤ p ∧ (p - 1) % m = 0) &&
      (List.range p).all fun d => decide (d < 2 ∨ p % d ≠ 0)

private theorem trialDivision_iff (m p : ℕ) :
    (decide (2 ≤ p ∧ (p - 1) % m = 0) &&
      (List.range p).all fun d => decide (d < 2 ∨ p % d ≠ 0)) = true ↔
    p.Prime ∧ m ∣ p - 1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.dvd_iff_mod_eq_zero, Nat.prime_def_lt']
  constructor
  · rintro ⟨⟨two, split⟩, h⟩
    exact ⟨⟨two, fun d hd lt => fun dvd => (h d lt).resolve_left (by omega)
      dvd⟩, split⟩
  · rintro ⟨⟨two, prime⟩, split⟩
    refine ⟨⟨two, split⟩, fun d lt => ?_⟩
    by_cases hd : d < 2
    · exact Or.inl hd
    · exact Or.inr fun eq => prime d (by omega) lt eq

theorem boundedSplitPrime_correct (m cap : ℕ) [NeZero m] :
    boundedSplitPrime m cap =
      if leastCyclotomicSplitPrime m ≤ cap then some (leastCyclotomicSplitPrime m) else none := by
  unfold boundedSplitPrime
  split
  next h =>
    apply List.find?_range_eq_some.mpr
    refine ⟨(trialDivision_iff ..).mpr (leastCyclotomicSplitPrime_spec m), List.mem_range.mpr (by omega), ?_⟩
    intro j hj
    simp only [Bool.not_eq_true', Bool.eq_false_iff]
    intro test
    obtain ⟨prime, split⟩ := (trialDivision_iff ..).mp test
    exact (Nat.not_le_of_lt hj) (leastCyclotomicSplitPrime_le prime split)
  next h =>
    apply List.find?_range_eq_none.mpr
    intro j hj
    simp only [Bool.not_eq_true', Bool.eq_false_iff]
    intro test
    obtain ⟨prime, split⟩ := (trialDivision_iff ..).mp test
    exact h ((leastCyclotomicSplitPrime_le prime split).trans (by omega))

/-- Binary conductor arithmetic and a unary bound suffice for polynomial-time search. -/
theorem boundedSplitPrime_poly {Γ : Ctx} {m cap : Γ.ι → ℕ}
    (hm : Poly Γ m) (hc : PolyU Γ cap) : Poly Γ fun i => boundedSplitPrime (m i) (cap i) := by
  let Δ := Γ.ext (fun _ => ℕ) fun i p => p ∈ List.range (cap i + 1)
  have hp : PolyU Δ fun j => j.2.1 :=
    PolyU.of_bd Poly.var (hc.bd.weaken.of_le fun j => by
      have h := List.mem_range.mp j.2.2
      omega)
  apply (Poly.list_range hc.un_succ).list_find?
  have cond : Poly Δ fun j => decide (2 ≤ j.2.1 ∧ (j.2.1 - 1) % m j.1 = 0) :=
    (((Poly.const 2).nat_le hp.toPoly).and'
      (((hp.toPoly.nat_sub (.const 1)).nat_mod hm.weaken).eq (.const 0))).decide
  have tests : Poly Δ fun j => (List.range j.2.1).all fun d => decide (d < 2 ∨ j.2.1 % d ≠ 0) :=
    (Poly.list_range hp).list_all (by poly)
  exact cond.bool_and tests

/-- Convert the real constants in a least-prime estimate to a single polynomial
search budget, and certify the resulting search in the program cost model. -/
theorem boundedSplitPrime_of_progression_estimate {C L : ℝ} (hC : 0 ≤ C)
    (estimate : ∀ m : ℕ, 2 ≤ m → ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD m] ∧
      (p : ℝ) ≤ C * (m : ℝ) ^ L) :
    ∃ c d : ℕ, (∀ (m : ℕ) [NeZero m], 2 ≤ m →
      boundedSplitPrime m (c * m ^ d) = some (leastCyclotomicSplitPrime m)) ∧
      ∀ {Γ : Ctx} {m : Γ.ι → ℕ}, PolyU Γ m →
        Poly Γ fun i => boundedSplitPrime (m i) (c * m i ^ d) := by
  obtain ⟨c, hc⟩ := exists_nat_ge C
  obtain ⟨d, hd⟩ := exists_nat_ge L
  refine ⟨c, d, ?_, fun hm => boundedSplitPrime_poly hm.toPoly ((Poly.un_const c).un_mul (hm.un_pow d))⟩
  intro m _ hm
  obtain ⟨p, prime, cong, bound⟩ := estimate m hm
  have split := (Nat.modEq_iff_dvd' prime.one_lt.le).mp cong.symm
  have hp : (p : ℝ) ≤ (c : ℝ) * (m : ℝ)^d := by
    apply bound.trans
    rw [← Real.rpow_natCast]
    exact mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm.trans' (by decide : 1 ≤ 2)) hd)
      (Real.rpow_nonneg (Nat.cast_nonneg m) _) (hC.trans hc)
  have boundNat : p ≤ c * m ^ d := by exact_mod_cast hp
  simp [boundedSplitPrime_correct, (leastCyclotomicSplitPrime_le prime split).trans boundNat]

end PrimeFiltration
