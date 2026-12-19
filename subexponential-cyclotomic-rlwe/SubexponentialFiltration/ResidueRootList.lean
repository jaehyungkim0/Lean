import PrimeFiltration.SmoothTotientResidueSearch

namespace SubexponentialFiltration

open QL PrimeFiltration

private def orderedRootTest (m p a : ℕ) : Bool :=
  decide (a ^ m % p = 1 % p) &&
    (List.range m).all fun j => decide (j = 0 ∨ a ^ j % p ≠ 1 % p)

private theorem orderedRootTest_iff {m p a : ℕ} [NeZero m] [NeZero p] :
    orderedRootTest m p a ↔ IsPrimitiveRoot (a : ZMod p) m := by
  have eq (j : ℕ) : a ^ j % p = 1 % p ↔ (a : ZMod p)^j = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' (a^j) 1 p).symm
  simp only [orderedRootTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, ne_eq, eq]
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

/-- All primitive roots, in increasing order of their representatives. -/
def splitRootList (m p : ℕ) : List ℕ :=
  (List.range p).filter (orderedRootTest m p)

theorem mem_splitRootList {m p a : ℕ} [NeZero m] [NeZero p] :
    a ∈ splitRootList m p ↔ a < p ∧ IsPrimitiveRoot (a : ZMod p) m := by
  rw [splitRootList,List.mem_filter,List.mem_range,orderedRootTest_iff]

theorem splitRootList_nodup (m p : ℕ) : (splitRootList m p).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem splitRootList_length {m p : ℕ} [NeZero m] [Fact p.Prime] (split : m ∣ p-1) :
    (splitRootList m p).length = m.totient := by
  classical
  obtain ⟨a,ha⟩ := exists_splitPrimitiveRoot split
  let val : ZMod p ↪ ℕ := ⟨ZMod.val,ZMod.val_injective p⟩
  have eq : (splitRootList m p).toFinset = (primitiveRoots m (ZMod p)).map val := by
    ext t
    rw [List.mem_toFinset,mem_splitRootList,Finset.mem_map]
    exact ⟨fun ⟨bound,root⟩ => ⟨(t : ZMod p),(mem_primitiveRoots (NeZero.pos m)).2 root,
      ZMod.val_natCast_of_lt bound⟩,fun ⟨z,pr,eq⟩ => by
      change z.val = t at eq
      subst t
      exact ⟨ZMod.val_lt z,by rw [ZMod.natCast_zmod_val]; exact (mem_primitiveRoots (NeZero.pos m)).1 pr⟩⟩
  rw [← List.toFinset_card_of_nodup (splitRootList_nodup m p),eq,Finset.card_map,ha.card_primitiveRoots]

theorem splitRootList_poly {Γ : Ctx} {m p : Γ.ι → ℕ} (hm : PolyU Γ m) (hp : PolyU Γ p)
    (pos : ∀ i, p i ≠ 0) : Poly Γ fun i => splitRootList (m i) (p i) := by
  apply (Poly.list_range hp).list_filter
  unfold orderedRootTest
  apply Poly.bool_and
  · exact ((Poly.var.nat_pow_mod hm.toPoly.weaken hp.toPoly.weaken (fun i => pos i.1)).eq
      ((QL.Poly.const 1).nat_mod hp.toPoly.weaken)).decide
  · apply (Poly.list_range hm.weaken).list_all
    exact ((Poly.var.eq (QL.Poly.const 0)).or (((Poly.var.weaken.nat_pow_mod Poly.var
      hp.toPoly.weaken.weaken (fun i => pos i.1.1)).eq
      ((QL.Poly.const 1).nat_mod hp.toPoly.weaken.weaken)).not)).decide

end SubexponentialFiltration
