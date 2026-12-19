import QL.Lattice.Hermitian.Degree.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic

namespace SubexponentialFiltration

open QL NumberField Module

/-- A proper modification killed by a rational prime power has index
at least that prime. This bound is independent of the lifting depth. -/
theorem primePower_relIndex_ge {G : Type} [AddCommGroup G] {X Y : AddSubgroup G}
    {p e : ℕ} (hp : p.Prime) (lt : X < Y) (finite : X.relIndex Y ≠ 0)
    (kill : ∀ y ∈ Y, p^e • y ∈ X) : p ≤ X.relIndex Y := by
  let W := X.comap Y.subtype
  have card : Nat.card (Y ⧸ W) = X.relIndex Y := rfl
  let : Finite (Y ⧸ W) := Nat.finite_of_card_ne_zero (card ▸ finite)
  obtain ⟨y,hy,hn⟩ : ∃ y ∈ Y, y ∉ X := SetLike.exists_of_lt lt
  let z : Y ⧸ W := QuotientAddGroup.mk ⟨y,hy⟩
  have nonzero : z ≠ 0 := by
    change (QuotientAddGroup.mk (⟨y,hy⟩ : Y) : Y ⧸ W) ≠ 0
    exact fun h => hn ((QuotientAddGroup.eq_zero_iff (⟨y,hy⟩ : Y)).mp h)
  have annihilated : p^e • z = 0 := by
    change p^e • QuotientAddGroup.mk' W ⟨y,hy⟩ = 0
    rw [← map_nsmul]
    change QuotientAddGroup.mk (p^e • (⟨y,hy⟩ : Y)) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact kill y hy
  have divides : addOrderOf z ∣ p^e := addOrderOf_dvd_iff_nsmul_eq_zero.mpr annihilated
  obtain ⟨k,_,pow⟩ := (Nat.dvd_prime_pow hp).mp divides
  have kpos : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega,pow_zero,AddMonoid.addOrderOf_eq_one_iff] at pow
    exact nonzero pow
  have last : addOrderOf z ∣ Nat.card (Y ⧸ W) := addOrderOf_dvd_natCard z
  exact ((by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos kpos : p ≤ p^k).trans
    (pow ▸ Nat.le_of_dvd (Nat.card_pos) last)).trans_eq card

theorem primePower_degree_gap {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {r : ℕ} (g : Metric F (Fin r) ℝ) {X Y : Submodule (𝓞 F) (Fin r → F)}
    {p e : ℕ} (hp : p.Prime) (fg : Y.FG) (lt : X < Y) (sameRank : moduleRank X = moduleRank Y)
    (kill : ∀ y ∈ Y, p^e • y ∈ X) :
    g.degree X ≤ g.degree Y - Real.log (p : ℝ) / finrank ℚ F := by
  have rank := (relIndex_ne_zero_iff fg lt.le).2 sameRank
  have h := primePower_relIndex_ge hp
    (show X.toAddSubgroup < Y.toAddSubgroup from lt) rank kill
  rw [g.deg_eq_sub_log_relIndex fg lt.le rank]
  have h' : (p : ℝ) ≤ (X.toAddSubgroup.relIndex Y.toAddSubgroup : ℝ) := by exact_mod_cast h
  have l := Real.log_le_log (Nat.cast_pos.mpr hp.pos) h'
  exact sub_le_sub_left (div_le_div_of_nonneg_right l (Nat.cast_nonneg _)) _

end SubexponentialFiltration
