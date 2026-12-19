import PrimeFiltration.PeriodTowerCells

namespace PrimeFiltration.OneField

open Finset

variable {p : ℕ} [Fact p.Prime]

private theorem towerNatCast_ne_zero {a : ℕ} (ha : 0 < a) (lt : a < p) :
    (a : ZMod p) ≠ 0 := by
  intro h
  have z := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt lt, ZMod.val_zero] at z
  omega

/-- The modular exponent enumeration is exactly the power subgroup. -/
theorem periodPowerExponents_spec (d a : ℕ) :
    a ∈ periodPowerExponents p d ↔
      ∃ u : periodPowerSubgroup p d, ((u.1 : (ZMod p)ˣ) : ZMod p).val = a := by
  constructor
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    rw [Finset.mem_erase, Finset.mem_range] at hb
    let u := Units.mk0 (b : ZMod p) (towerNatCast_ne_zero (Nat.pos_of_ne_zero hb.1) hb.2)
    refine ⟨⟨u^d,⟨u,rfl⟩⟩,?_⟩
    change ((u ^ d : (ZMod p)ˣ) : ZMod p).val = b^d % p
    rw [Units.val_pow_eq_pow_val]
    change ((b : ZMod p)^d).val = _
    rw [← Nat.cast_pow, ZMod.val_natCast]
  · rintro ⟨⟨_,⟨u,rfl⟩⟩,rfl⟩
    let b := (u : ZMod p).val
    have bn : b ≠ 0 := fun z => u.ne_zero ((ZMod.val_eq_zero _).1 z)
    have lt := (u : ZMod p).val_lt
    refine Finset.mem_image.2 ⟨b,Finset.mem_erase.2 ⟨bn,Finset.mem_range.2 lt⟩,?_⟩
    change b^d % p = ((u^d : (ZMod p)ˣ) : ZMod p).val
    rw [← ZMod.val_natCast (n := p) (b^d), Nat.cast_pow, ZMod.natCast_zmod_val, Units.val_pow_eq_pow_val]

theorem periodPowerCell_spec (d : ℕ) (r : (ZMod p)ˣ) (a : ℕ) :
    a ∈ periodPowerCell p d (r : ZMod p).val ↔
      ∃ u : periodPowerSubgroup p d, ((r * u.1 : (ZMod p)ˣ) : ZMod p).val = a := by
  constructor
  · intro ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨u,rfl⟩ := (periodPowerExponents_spec d b).1 hb
    exact ⟨u, by
      rw [Units.val_mul, ZMod.val_mul]⟩
  · rintro ⟨u,rfl⟩
    refine Finset.mem_image.2 ⟨(u.1 : ZMod p).val,
      (periodPowerExponents_spec d _).2 ⟨u,rfl⟩,?_⟩
    rw [Units.val_mul, ZMod.val_mul]

theorem periodPowerCell_mem_self (d : ℕ) (r : (ZMod p)ˣ) :
    (r : ZMod p).val ∈ periodPowerCell p d (r : ZMod p).val :=
  (periodPowerCell_spec d r _).2 ⟨1, by simp⟩

theorem periodPowerCell_nonzero (d : ℕ) (r : (ZMod p)ˣ) {a : ℕ}
    (mem : a ∈ periodPowerCell p d (r : ZMod p).val) : 0 < a ∧ a < p := by
  obtain ⟨u,rfl⟩ := (periodPowerCell_spec d r a).1 mem
  exact ⟨Nat.pos_of_ne_zero (fun z => (r * u.1).ne_zero ((ZMod.val_eq_zero _).1 z)), _root_.ZMod.val_lt _⟩

theorem periodPowerCell_eq_of_mem (d : ℕ) (r s : (ZMod p)ˣ)
    (mem : (s : ZMod p).val ∈ periodPowerCell p d (r : ZMod p).val) :
    periodPowerCell p d (s : ZMod p).val = periodPowerCell p d (r : ZMod p).val := by
  obtain ⟨u, e⟩ := (periodPowerCell_spec d r _).1 mem
  have se : r * u.1 = s := Units.ext (ZMod.val_injective p e)
  subst s
  ext a
  simp only [periodPowerCell_spec, mul_assoc]
  exact ⟨fun ⟨v,h⟩ => ⟨u*v,h⟩, fun ⟨v,h⟩ => ⟨u⁻¹*v,by simpa [mul_assoc] using h⟩⟩

end PrimeFiltration.OneField
