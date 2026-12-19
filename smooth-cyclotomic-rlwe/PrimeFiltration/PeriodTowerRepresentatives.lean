import PrimeFiltration.PeriodTowerExponentSemantics

namespace PrimeFiltration.OneField

open Finset Module

variable {p : ℕ} [Fact p.Prime]

theorem periodPowerCell_mem_iff_quotient (d : ℕ) (r s : (ZMod p)ˣ) :
    (s : ZMod p).val ∈ periodPowerCell p d (r : ZMod p).val ↔
      QuotientGroup.mk' (periodPowerSubgroup p d) r = QuotientGroup.mk' (periodPowerSubgroup p d) s := by
  rw [periodPowerCell_spec, QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨u,eq⟩
    exact ⟨u.1,u.2,Units.ext (ZMod.val_injective p eq)⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩

omit [Fact p.Prime] in
private theorem representative_range {d a : ℕ} (ha : a ∈ periodTowerRepresentatives p d) :
    a ≠ 0 ∧ a < p := by
  have h := (Finset.mem_filter.1 ha).1
  rwa [Finset.mem_erase, Finset.mem_range] at h

private noncomputable def representativeUnit (d : ℕ) (a : periodTowerRepresentatives p d) :
    (ZMod p)ˣ := Units.mk0 (a.val : ZMod p) (by
      intro e
      have h := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt (representative_range a.2).2, ZMod.val_zero] at h
      exact (representative_range a.2).1 h)

private theorem representativeUnit_val (d : ℕ) (a : periodTowerRepresentatives p d) :
    (representativeUnit d a : ZMod p).val = a.val :=
  ZMod.val_natCast_of_lt (representative_range a.2).2

/-- The program's minimal representatives enumerate the subgroup quotient
without repetition. -/
noncomputable def periodRepresentativeEquiv (p : ℕ) [Fact p.Prime] (d : ℕ) :
    periodTowerRepresentatives p d ≃ ((ZMod p)ˣ ⧸ periodPowerSubgroup p d) := by
  let H := periodPowerSubgroup p d
  let r := representativeUnit (p := p) d
  refine Equiv.ofBijective (QuotientGroup.mk' H ∘ r) ⟨?_,?_⟩
  · intro a b h
    have hq : QuotientGroup.mk' H (r a) = QuotientGroup.mk' H (r b) := h
    have ab := (periodPowerCell_mem_iff_quotient d (r a) (r b)).2 hq
    have ba := (periodPowerCell_mem_iff_quotient d (r b) (r a)).2 hq.symm
    rw [representativeUnit_val, representativeUnit_val] at ab ba
    exact Subtype.ext (le_antisymm ((Finset.mem_filter.1 a.2).2 _ ab) ((Finset.mem_filter.1 b.2).2 _ ba))
  · intro q
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective H q
    let C := periodPowerCell p d (u : ZMod p).val
    have ne : C.Nonempty := ⟨_,periodPowerCell_mem_self d u⟩
    let a := C.min' ne
    have aC : a ∈ C := C.min'_mem ne
    have aB := periodPowerCell_nonzero d u aC
    let z : (ZMod p)ˣ := Units.mk0 (a : ZMod p) (by
      intro e
      have h := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt aB.2, ZMod.val_zero] at h
      exact aB.1.ne' h)
    have za : (z : ZMod p).val = a := ZMod.val_natCast_of_lt aB.2
    have zC : (z : ZMod p).val ∈ C := za.symm ▸ aC
    have cells := periodPowerCell_eq_of_mem d u z zC
    have aRep : a ∈ periodTowerRepresentatives p d := by
      apply Finset.mem_filter.2
      refine ⟨Finset.mem_erase.2 ⟨aB.1.ne',Finset.mem_range.2 aB.2⟩, fun b hb => ?_⟩
      rw [← za, cells] at hb
      exact C.min'_le b hb
    refine ⟨⟨a,aRep⟩,?_⟩
    change QuotientGroup.mk' H (r ⟨a,aRep⟩) = QuotientGroup.mk' H u
    have eq : r ⟨a,aRep⟩ = z := Units.ext (ZMod.val_injective p ((representativeUnit_val d _).trans za.symm))
    rw [eq]
    exact ((periodPowerCell_mem_iff_quotient d u z).1 zC).symm

theorem periodTowerRepresentatives_card {d : ℕ} (dvd : d ∣ p-1) :
    (periodTowerRepresentatives p d).card = d := by
  let H := periodPowerSubgroup p d
  have eq := Nat.card_congr (periodRepresentativeEquiv p d)
  rw [Nat.card_eq_fintype_card (α := periodTowerRepresentatives p d), Fintype.card_coe] at eq
  rw [eq]
  have h := Subgroup.card_mul_index H
  rw [H.index_eq_card, show Nat.card H = (p-1)/d from periodPowerSubgroup_card dvd,
    Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units] at h
  conv at h => rhs; rw [← Nat.mul_div_cancel' dvd]
  have pos : 0 < (p-1)/d := by rw [← periodPowerSubgroup_card (p := p) dvd]; exact Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left pos (h.trans (Nat.mul_comm _ _))

/-- The representative in the same order as the written cell list. -/
noncomputable def periodTowerOrderedUnit {d : ℕ} (dvd : d ∣ p-1) (i : Fin d) : (ZMod p)ˣ :=
  representativeUnit d ((periodTowerRepresentatives p d).orderIsoOfFin (periodTowerRepresentatives_card dvd) i)

noncomputable def periodTowerCellFamily {d : ℕ} (dvd : d ∣ p-1) (i : Fin d) : Finset (ZMod p) :=
  (periodPowerCell p d ((periodTowerOrderedUnit dvd i : (ZMod p)ˣ) : ZMod p).val).image Nat.cast

theorem periodTowerCellFamily_coset {d : ℕ} (dvd : d ∣ p-1) (i : Fin d) (a : ZMod p) :
    a ∈ periodTowerCellFamily dvd i ↔
      ∃ u : periodPowerSubgroup p d, a = ↑(periodTowerOrderedUnit dvd i * u.1) := by
  unfold periodTowerCellFamily
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨u,rfl⟩ := (periodPowerCell_spec d _ b).1 hb
    exact ⟨u, ZMod.natCast_zmod_val _⟩
  · rintro ⟨u,rfl⟩
    exact ⟨_,(periodPowerCell_spec d _ _).2 ⟨u,rfl⟩,ZMod.natCast_zmod_val _⟩

theorem periodTowerCellFamily_image {d : ℕ} (dvd : d ∣ p-1) (i : Fin d) :
    (periodTowerCellFamily dvd i).image ZMod.val =
      periodPowerCell p d ((periodTowerOrderedUnit dvd i : (ZMod p)ˣ) : ZMod p).val := by
  unfold periodTowerCellFamily
  rw [Finset.image_image]
  let C := periodPowerCell p d ((periodTowerOrderedUnit dvd i : (ZMod p)ˣ) : ZMod p).val
  calc
    C.image (ZMod.val ∘ Nat.cast) = C.image id := Finset.image_congr fun a ha =>
      ZMod.val_natCast_of_lt (periodPowerCell_nonzero d _ ha).2
    _ = C := Finset.image_id

/-- Each nonzero exponent belongs to exactly one computed cell. -/
theorem periodTowerCellFamily_partition {d : ℕ} (dvd : d ∣ p-1) (a : ZMod p) (ane : a ≠ 0) :
    ∃! i, a ∈ periodTowerCellFamily dvd i := by
  let u := Units.mk0 a ane
  let e := ((periodTowerRepresentatives p d).orderIsoOfFin
    (periodTowerRepresentatives_card dvd)).toEquiv.trans (periodRepresentativeEquiv p d)
  have equiv (i : Fin d) : a ∈ periodTowerCellFamily dvd i ↔
      e i = QuotientGroup.mk' (periodPowerSubgroup p d) u := by
    change a ∈ periodTowerCellFamily dvd i ↔
      QuotientGroup.mk' (periodPowerSubgroup p d) (periodTowerOrderedUnit dvd i) =
        QuotientGroup.mk' (periodPowerSubgroup p d) u
    rw [periodTowerCellFamily_coset, QuotientGroup.mk'_eq_mk']
    exact ⟨fun ⟨v,h⟩ => ⟨v.1,v.2,(Units.ext h).symm⟩,
      fun ⟨v,h,eq⟩ => ⟨⟨v,h⟩,congrArg Units.val eq.symm⟩⟩
  exact ⟨e.symm _, (equiv _).2 (e.apply_symm_apply _), fun i hi => e.injective
    (((equiv i).1 hi).trans (e.apply_symm_apply _).symm)⟩

theorem periodTowerCellFamily_write {d : ℕ} (dvd : d ∣ p-1) :
    writeCells (periodTowerCellFamily dvd) = periodTowerCells p d := by
  unfold writeCells periodTowerCells
  simp only [periodTowerCellFamily_image, periodTowerOrderedUnit, representativeUnit_val,
    Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
  apply List.ext_getElem
  · simp [periodTowerRepresentatives_card dvd]
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_map]
    rfl

end PrimeFiltration.OneField
