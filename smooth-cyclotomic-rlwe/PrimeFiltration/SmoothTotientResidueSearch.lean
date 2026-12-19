import PrimeFiltration.SmoothTotientSplitBound

namespace PrimeFiltration

open QL

private def rootTest (m p a : ℕ) : Bool :=
  decide (a ^ m % p = 1 % p) &&
    (List.range m).all fun j => decide (j = 0 ∨ a ^ j % p ≠ 1 % p)

private theorem rootTest_iff {m p a : ℕ} [NeZero m] [NeZero p] :
    rootTest m p a ↔ IsPrimitiveRoot (a : ZMod p) m := by
  have eq (j : ℕ) : a ^ j % p = 1 % p ↔ (a : ZMod p)^j = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' (a^j) 1 p).symm
  simp only [rootTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, ne_eq, eq]
  constructor
  · rintro ⟨one, least⟩
    obtain ⟨k, pos, root⟩ := IsPrimitiveRoot.exists_pos one (NeZero.ne m)
    have dvd := root.dvd_of_pow_eq_one m one
    have le := Nat.le_of_dvd (NeZero.pos m) dvd
    have same : k = m := by
      by_contra h
      exact (least k (lt_of_le_of_ne le h)).elim pos.ne' (fun bad => bad root.pow_eq_one)
    exact same ▸ root
  · intro h
    exact ⟨h.pow_eq_one, fun j lt => or_iff_not_imp_left.mpr fun pos => h.pow_ne_one_of_pos_of_lt pos lt⟩

/-- First residue representative of exact order m. -/
def splitRootSearch (m p : ℕ) : Option ℕ := (List.range p).find? (rootTest m p)

theorem splitRootSearch_spec {m p : ℕ} [NeZero m] [hp : Fact p.Prime] (split : m ∣ p-1) :
    ∃ a < p, splitRootSearch m p = some a ∧ IsPrimitiveRoot (a : ZMod p) m := by
  obtain ⟨x, root⟩ := exists_splitPrimitiveRoot split
  have ok : ((List.range p).find? (rootTest m p)).isSome := List.find?_isSome.mpr
    ⟨x.val, List.mem_range.mpr x.val_lt, (rootTest_iff (p := p) (m := m)).mpr (by rwa [ZMod.natCast_zmod_val])⟩
  obtain ⟨a, found⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨a, List.mem_range.mp (List.mem_of_find?_eq_some found), found,
    rootTest_iff.mp (List.find?_some found)⟩

theorem splitRootSearch_poly {Γ : Ctx} {m p : Γ.ι → ℕ} (hm : PolyU Γ m) (hp : PolyU Γ p)
    (pos : ∀ i, p i ≠ 0) : Poly Γ fun i => splitRootSearch (m i) (p i) := by
  apply (Poly.list_range hp).list_find?
  unfold rootTest
  apply Poly.bool_and
  · exact ((Poly.var.nat_pow_mod hm.toPoly.weaken hp.toPoly.weaken (fun i => pos i.1)).eq
      ((QL.Poly.const 1).nat_mod hp.toPoly.weaken)).decide
  · apply (Poly.list_range hm.weaken).list_all
    exact ((Poly.var.eq (QL.Poly.const 0)).or (((Poly.var.weaken.nat_pow_mod Poly.var
      hp.toPoly.weaken.weaken (fun i => pos i.1.1)).eq
      ((QL.Poly.const 1).nat_mod hp.toPoly.weaken.weaken)).not)).decide

/-- For the least split prime the search for the image of the ambient generator
also takes polynomial time in the unary conductor alone. -/
theorem cyclotomic_splitRoot_poly {Γ : Ctx} {m : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    (hm : PolyU Γ m) (large : ∀ i, 2 ≤ m i) :
    Poly Γ fun i => splitRootSearch (m i) (leastCyclotomicSplitPrime (m i)) := by
  obtain ⟨D, bound⟩ := cyclotomic_splitPrime_polynomial
  exact splitRootSearch_poly hm (PolyU.of_bd (cyclotomic_splitPrime_poly hm large)
    ((hm.un_pow D).bd.of_le fun i => bound (m i) (large i))) fun i => NeZero.ne _

/-- Reduce an integral power-basis expansion at the selected residue root. -/
def writtenResidueEval (p a : ℕ) (coeffs : List ℤ) : ZMod p :=
  ∑ j ∈ Finset.range coeffs.length, (coeffs.getD j 0 : ZMod p) * (a : ZMod p)^j

theorem writtenResidueEval_spec {m p a : ℕ} [NeZero m] [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (split : m ∣ p-1) (h : IsPrimitiveRoot (a : ZMod p) m)
    (coeffs : List ℤ) :
    splitResidueHom root split h
      (∑ j ∈ Finset.range coeffs.length, (coeffs.getD j 0 : NumberField.RingOfIntegers K) *
        root.toInteger^j) = writtenResidueEval p a coeffs := by
  simp [writtenResidueEval, splitResidueHom_root]

theorem writtenResidueEval_poly {Γ : Ctx} {p a : Γ.ι → ℕ} [∀ i, NeZero (p i)]
    {coeffs : Γ.ι → List ℤ} (hp : Poly Γ p) (ha : Poly Γ a) (hc : Poly Γ coeffs) :
    Poly Γ fun i => writtenResidueEval (p i) (a i) (coeffs i) := by
  unfold writtenResidueEval
  apply Poly.finset_sum hp.zmod_one (Poly.finset_range hc.un_length)
  exact (hp.weaken.zmod_intCast (hc.weaken.list_getD Poly.var (QL.Poly.const 0))).zmod_mul
    ((hp.zmod_natCast ha).weaken.zmod_pow' Poly.var)

end PrimeFiltration
