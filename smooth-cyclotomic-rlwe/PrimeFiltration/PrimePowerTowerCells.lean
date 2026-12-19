import PrimeFiltration.PrimePowerTowerFields
import QL.Data.Ring.ZMod
import QL.Data.Sets.Finset
import QL.Data.Ring.Sum

namespace PrimeFiltration

open QL

/-- The integer representatives of the d-th powers of units. -/
def primePowerUnitPowers (m d : ℕ) : Finset ℕ :=
  ((Finset.range m).filter (fun x => x.Coprime m)).image (fun x => x^d % m)

theorem primePowerUnitPowers_poly {Γ : Ctx} {m d : Γ.ι → ℕ}
    (hm : PolyU Γ m) (hd : PolyU Γ d) :
    Poly Γ fun i => primePowerUnitPowers (m i) (d i) := by
  unfold primePowerUnitPowers
  exact ((Poly.finset_range hm).finset_filter (Poly.var.nat_coprime hm.toPoly.weaken)).finset_image
    ((Poly.var.nat_pow hd.weaken).nat_mod hm.toPoly.weaken)

/-- The written section averages the least-residue lift. The modulus
of the section's target is m and the reduction modulus is r. -/
def primePowerDeletion (m r d x : ℕ) : ZMod m :=
  let H := primePowerUnitPowers m d
  (H.card : ZMod m)⁻¹ *
    ((∑ g ∈ H, ((g : ZMod m)⁻¹).val * ((g * x) % r) : ℕ) : ZMod m)

theorem primePowerDeletion_poly {Γ : Ctx} {m r d x : Γ.ι → ℕ}
    (hm : PolyU Γ m) (hr : Poly Γ r) (hd : PolyU Γ d) (hx : Poly Γ x) :
    Poly Γ fun i => primePowerDeletion (m i) (r i) (d i) (x i) := by
  unfold primePowerDeletion
  have H := primePowerUnitPowers_poly hm hd
  have inverse := (hm.toPoly.zmod_natCast H.finset_card_nat).zmod_inv
  let D := Γ.ext (fun _ => ℕ) fun i g => g ∈ primePowerUnitPowers (m i) (d i)
  have g : Poly D fun q => q.2.1 := Poly.var
  have inner := (hm.toPoly.weaken.zmod_natCast g).zmod_inv.zmod_val.nat_mul
    ((g.nat_mul hx.weaken).nat_mod hr.weaken)
  exact inverse.zmod_mul (hm.toPoly.zmod_natCast (H.finset_sum_nat inner))

/-- Keep the exponents outside the image of the section. One checks an
exponent by evaluating the section at its own reduction. -/
def primePowerRetained (m r d : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun x => (primePowerDeletion m r d (x % r)).val ≠ x)

theorem primePowerRetained_poly {Γ : Ctx} {m r d : Γ.ι → ℕ}
    (hm : PolyU Γ m) (hr : Poly Γ r) (hd : PolyU Γ d) :
    Poly Γ fun i => primePowerRetained (m i) (r i) (d i) := by
  unfold primePowerRetained
  let D := Γ.ext (fun _ => ℕ) fun i x => x ∈ Finset.range (m i)
  have x : Poly D fun q => q.2.1 := Poly.var
  have del := primePowerDeletion_poly hm.weaken hr.weaken hd.weaken (x.nat_mod hr.weaken)
  exact (Poly.finset_range hm).finset_filter (del.zmod_val.eq Poly.var).not

/-- An orbit of the power subgroup, represented by its reduced exponents. -/
def primePowerTameCell (m d x : ℕ) : Finset ℕ :=
  (primePowerUnitPowers m d).image (fun g => (g * x) % m)

theorem primePowerTameCell_poly {Γ : Ctx} {m d x : Γ.ι → ℕ}
    (hm : PolyU Γ m) (hd : PolyU Γ d) (hx : Poly Γ x) :
    Poly Γ fun i => primePowerTameCell (m i) (d i) (x i) :=
  (primePowerUnitPowers_poly hm hd).finset_image ((Poly.var.nat_mul hx.weaken).nat_mod hm.toPoly.weaken)

def primePowerTameRepresentatives (m r d : ℕ) : Finset ℕ :=
  (primePowerRetained m r d).filter (fun x => ∀ y ∈ primePowerTameCell m d x, x ≤ y)

/-- Order retained orbits by their least exponents, and each orbit by
its exponents. This fixes the coordinates of recursive calls. -/
def primePowerTameCells (m r d : ℕ) : List (List ℕ) :=
  ((primePowerTameRepresentatives m r d).sort (· ≤ ·)).map (fun x => (primePowerTameCell m d x).sort (· ≤ ·))

theorem primePowerTameCells_poly {Γ : Ctx} {m r d : Γ.ι → ℕ}
    (hm : PolyU Γ m) (hr : Poly Γ r) (hd : PolyU Γ d) :
    Poly Γ fun i => primePowerTameCells (m i) (r i) (d i) := by
  let R i := primePowerRetained (m i) (r i) (d i)
  let D := Γ.ext (fun _ => ℕ) fun i x => x ∈ R i
  let cell (q : D.ι) := primePowerTameCell (m q.1) (d q.1) q.2.1
  have hcell : Poly D cell := primePowerTameCell_poly hm.weaken hd.weaken Poly.var
  have compare : Poly (D.ext (fun _ => ℕ) fun q y => y ∈ cell q) fun q => q.1.2.1 ≤ q.2.1 :=
    Poly.var.weaken.nat_le Poly.var
  have test : Poly D fun q => ∀ y ∈ cell q, q.2.1 ≤ y :=
    Poly.finset_forall (s := cell) (P := fun q y => q.2.1 ≤ y) hcell compare
  have reps := Poly.finset_filter (s := R)
    (P := fun i x => ∀ y ∈ primePowerTameCell (m i) (d i) x, x ≤ y)
    (primePowerRetained_poly hm hr hd) test
  have sort {Δ : Ctx} {S : Δ.ι → Finset ℕ} (hS : Poly Δ S) :
      Poly Δ fun i => (S i).sort (· ≤ ·) := by
    have le : Poly (Δ.all fun _ => ℕ × ℕ) fun i => i.2.1.1 ≤ i.2.1.2 :=
      Poly.var.fst.nat_le Poly.var.snd
    exact hS.finset_sort le
  unfold primePowerTameCells primePowerTameRepresentatives
  exact (sort reps).list_map (sort (primePowerTameCell_poly hm.weaken hd.weaken Poly.var))

/-- The written subgroup agrees with the power subgroup in the unit group. -/
theorem primePowerUnitPowers_spec {m : ℕ} [NeZero m] (d a : ℕ) :
    a ∈ primePowerUnitPowers m d ↔
      ∃ u : primePowerSubgroup m d, ((u.1 : (ZMod m)ˣ) : ZMod m).val = a := by
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    have cop := (Finset.mem_filter.mp hb).2
    let u := ZMod.unitOfCoprime b cop
    refine ⟨⟨u^d, ⟨u, rfl⟩⟩, ?_⟩
    rw [Units.val_pow_eq_pow_val]
    change ((b : ZMod m)^d).val = _
    rw [← Nat.cast_pow, ZMod.val_natCast]
  · rintro ⟨⟨_, ⟨u, rfl⟩⟩, rfl⟩
    let b := (u : ZMod m).val
    refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (u : ZMod m).val_lt, ZMod.val_coe_unit_coprime u⟩, ?_⟩
    change b^d % m = ((u^d : (ZMod m)ˣ) : ZMod m).val
    rw [← ZMod.val_natCast (n := m) (b^d), Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]

theorem primePowerTameCell_spec {m : ℕ} [NeZero m] (d : ℕ) (x : ZMod m) (a : ℕ) :
    a ∈ primePowerTameCell m d x.val ↔
      ∃ u : primePowerSubgroup m d, ((u.1 : ZMod m) * x).val = a := by
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨u, rfl⟩ := (primePowerUnitPowers_spec d b).mp hb
    exact ⟨u, ZMod.val_mul _ _⟩
  · rintro ⟨u, rfl⟩
    exact Finset.mem_image.mpr ⟨(u.1 : ZMod m).val,
      (primePowerUnitPowers_spec d _).mpr ⟨u, rfl⟩, (ZMod.val_mul _ _).symm⟩

end PrimeFiltration
