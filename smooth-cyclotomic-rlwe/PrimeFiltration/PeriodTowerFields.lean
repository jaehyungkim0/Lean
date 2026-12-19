import PrimeFiltration.PeriodPresentation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace PrimeFiltration.OneField

open Module NumberField
open IsCyclotomicExtension

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K]

/-- In the cyclic exponent group, this is the subgroup with intended index
d when d divides p minus one. -/
def periodPowerSubgroup (p : ℕ) [Fact p.Prime] (d : ℕ) : Subgroup (ZMod p)ˣ :=
  (powMonoidHom d).range

noncomputable def periodExponentEquiv (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [NumberField K] [IsCyclotomicExtension {p} ℚ K] : (K ≃ₐ[ℚ] K) ≃* (ZMod p)ˣ :=
  autEquivPow (K := ℚ) K (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos)

/-- The intermediate field corresponding to the elementary power subgroup. -/
noncomputable def periodTowerField (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [NumberField K] [IsCyclotomicExtension {p} ℚ K] (d : ℕ) : IntermediateField ℚ K :=
  IntermediateField.fixedField ((periodPowerSubgroup p d).comap (periodExponentEquiv p K).toMonoidHom)

theorem periodPowerSubgroup_card {d : ℕ} (div : d ∣ p-1) :
    Nat.card (periodPowerSubgroup p d) = (p-1) / d := by
  unfold periodPowerSubgroup
  rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units, Nat.gcd_eq_right div]

theorem periodPowerSubgroup_le {d e : ℕ} (de : d ∣ e) :
    periodPowerSubgroup p e ≤ periodPowerSubgroup p d := by
  obtain ⟨k,rfl⟩ := de
  rintro _ ⟨x,rfl⟩
  exact ⟨x^k, by simp only [powMonoidHom_apply, ← pow_mul, Nat.mul_comm k d]⟩

theorem periodTowerField_le {d e : ℕ} (de : d ∣ e) :
    periodTowerField p K d ≤ periodTowerField p K e :=
  IntermediateField.fixedField_le (Subgroup.comap_mono (periodPowerSubgroup_le de))

theorem periodTowerField_degree {d : ℕ} (div : d ∣ p-1) :
    finrank ℚ (periodTowerField p K d) = d := by
  let E := periodTowerField p K d
  let G := periodPowerSubgroup p d
  let H := G.comap (periodExponentEquiv p K).toMonoidHom
  have eq : finrank E K = (p-1)/d := by
    rw [show finrank E K = Nat.card H from IntermediateField.finrank_fixedField_eq_card H]
    change Nat.card (G.comap (periodExponentEquiv p K).toMonoidHom) = _
    rw [Subgroup.comap_equiv_eq_map_symm']
    exact (Nat.card_congr ((periodExponentEquiv p K).symm.subgroupMap G).toEquiv).symm.trans
      (periodPowerSubgroup_card div)
  have deg := finrank_mul_finrank ℚ E K
  have q : finrank ℚ K = p-1 := by
    rw [IsCyclotomicExtension.finrank (n := p) (K := ℚ) (L := K)
      (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos), Nat.totient_prime Fact.out]
  rw [eq,q] at deg
  conv at deg => rhs; rw [← Nat.mul_div_cancel' div]
  have pos : 0 < (p-1)/d := eq ▸ finrank_pos
  exact Nat.eq_of_mul_eq_mul_right pos deg

/-- A nested field of the chosen divisor degree sits in any given
upper intermediate field of divisible degree. -/
theorem periodTowerField_le_of_dvd (L : IntermediateField ℚ K) {d : ℕ}
    (div : d ∣ finrank ℚ L) : periodTowerField p K d ≤ L := by
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let e := periodExponentEquiv p K
  let H := L.fixingSubgroup.map e.toMonoidHom
  have Ldeg : finrank ℚ K = p-1 := by
    rw [IsCyclotomicExtension.finrank (n := p) (K := ℚ) (L := K)
      (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos), Nat.totient_prime Fact.out]
  have divides : finrank ℚ L ∣ p-1 := ⟨finrank L K, Ldeg.symm.trans (finrank_mul_finrank ℚ L K).symm⟩
  have hc : Nat.card H = finrank L K := by
    change Nat.card (L.fixingSubgroup.map (e : (K ≃ₐ[ℚ] K) →* (ZMod p)ˣ)) = _
    rw [← Nat.card_congr (e.subgroupMap L.fixingSubgroup).toEquiv,
      Nat.card_congr L.fixingSubgroupEquiv.toEquiv, IsGalois.card_aut_eq_finrank]
  have hEq : H = periodPowerSubgroup p (finrank ℚ L) := by
    apply IsCyclic.subgroup_eq_iff_card_eq.2
    rw [hc, periodPowerSubgroup_card divides, ← Ldeg, ← finrank_mul_finrank ℚ L K,
      Nat.mul_div_cancel_left _ finrank_pos]
  rw [← IsGalois.fixedField_fixingSubgroup L]
  apply IntermediateField.fixedField_le
  intro σ hσ
  change e σ ∈ periodPowerSubgroup p d
  apply periodPowerSubgroup_le div
  exact hEq ▸ Subgroup.mem_map_of_mem e.toMonoidHom hσ

end PrimeFiltration.OneField
