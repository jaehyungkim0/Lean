import PrimeFiltration.PrimePowerCoordinates
import Mathlib.Data.ZMod.Units

namespace PrimeFiltration

/-- Averaging any section against the unit action gives an equivariant
section when supplied with the reciprocal of the group order. -/
theorem equivariant_average_spec {G R S : Type*} [Group G] [Fintype G]
    [CommRing R] [CommRing S] (f : R →+* S) (ρ : G →* Rˣ)
    (s₀ : S → R) (hs₀ : ∀ x, f (s₀ x) = x) (hs₀zero : s₀ 0 = 0)
    (w : R) (hcard : w * (Fintype.card G : R) = 1) :
    let s (x : S) := w * ∑ g : G, (ρ g⁻¹ : R) * s₀ (f (ρ g : R) * x)
    (∀ x, f (s x) = x) ∧ s 0 = 0 ∧
      ∀ g x, s (f (ρ g : R) * x) = (ρ g : R) * s x := by
  intro s
  refine ⟨?_, by simp [s, hs₀zero], ?_⟩
  · intro x
    simp only [s, map_mul, map_sum, hs₀]
    have inner (g : G) : f (ρ g⁻¹ : R) * (f (ρ g : R) * x) = x := by
      rw [← mul_assoc, ← map_mul, ← Units.val_mul, ← ρ.map_mul, inv_mul_cancel,
        map_one, Units.val_one, map_one, one_mul]
    simp_rw [inner]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← map_natCast f,
      ← mul_assoc, ← map_mul, hcard, map_one, one_mul]
  · intro g x
    unfold s
    rw [mul_left_comm (ρ g : R)]
    apply congrArg (fun y : R => w * y)
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight g)
      (fun h : G => (ρ h⁻¹ : R) * s₀ (f (ρ h : R) * (f (ρ g : R) * x)))
      (fun h : G => (ρ g : R) * ((ρ h⁻¹ : R) * s₀ (f (ρ h : R) * x))) fun h => ?_
    change (ρ h⁻¹ : R) * s₀ (f (ρ h : R) * (f (ρ g : R) * x)) =
      (ρ g : R) * ((ρ (h * g)⁻¹ : R) * s₀ (f (ρ (h * g) : R) * x))
    rw [← mul_assoc (f (ρ h : R)), ← map_mul, ← Units.val_mul, ← ρ.map_mul,
      ← mul_assoc (ρ g : R), ← Units.val_mul, ← ρ.map_mul, mul_inv_rev,
      ← mul_assoc, mul_inv_cancel, one_mul]

/-- An equivariant section of a surjective ring map for the action by a
finite group of units. Averaging a section makes it equivariant when
the group order is invertible. -/
theorem exists_equivariant_section {G R S : Type*} [Group G] [Fintype G]
    [CommRing R] [CommRing S] (f : R →+* S) (surj : Function.Surjective f)
    (ρ : G →* Rˣ) (hcard : IsUnit (Fintype.card G : R)) :
    ∃ s : S → R, (∀ x, f (s x) = x) ∧ s 0 = 0 ∧
      ∀ g x, s (f (ρ g : R) * x) = (ρ g : R) * s x := by
  classical
  obtain ⟨u, hu⟩ := hcard
  let s₀ (x : S) := if x = 0 then (0 : R) else Function.surjInv surj x
  have hs₀ (x : S) : f (s₀ x) = x := by
    by_cases h : x = 0
    · simp [s₀, h]
    · simpa [s₀, h] using Function.surjInv_eq surj x
  refine ⟨_, equivariant_average_spec f ρ s₀ hs₀ (by simp [s₀]) (↑u⁻¹ : R) ?_⟩
  rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- At consecutive prime-power levels, an exponent subgroup of order prime
to the conductor prime admits a stable set of deleted exponents, one per
fiber. The zero fiber has zero as its deleted exponent. -/
theorem primePower_exists_equivariant_deletion {p : ℕ} (prime : p.Prime) (a : ℕ)
    (H : Subgroup (ZMod (p ^ (a + 1)))ˣ) (tame : ¬p ∣ Nat.card H) :
    let reduction := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
    ∃ s : ZMod (p ^ a) → ZMod (p ^ (a + 1)),
      (∀ x, reduction (s x) = x) ∧ s 0 = 0 ∧
      ∀ (g : H) x, s (reduction ((g : (ZMod (p ^ (a + 1)))ˣ) : ZMod (p ^ (a + 1))) * x) =
        ((g : (ZMod (p ^ (a + 1)))ˣ) : ZMod (p ^ (a + 1))) * s x := by
  let reduction := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ prime.ne_zero⟩
  let : Fintype H := Fintype.ofFinite H
  have card : IsUnit (Fintype.card H : ZMod (p ^ (a + 1))) := by
    rw [← Nat.card_eq_fintype_card, ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff (Nat.succ_pos a), Nat.coprime_comm,
      prime.coprime_iff_not_dvd]
    exact tame
  exact exists_equivariant_section reduction (ZMod.castHom_surjective _) H.subtype card

/-- Reduction to the base prime is injective on every subgroup whose
order is prime to that prime. -/
theorem primePower_unitsMap_injective_on_tame {p a : ℕ} (hp : p.Prime)
    (H : Subgroup (ZMod (p ^ (a + 1)))ˣ) (tame : ¬p ∣ Nat.card H) :
    Function.Injective ((ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero a))).comp H.subtype) := by
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let f : (ZMod (p ^ (a + 1)))ˣ →* (ZMod p)ˣ :=
    ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero a))
  have hk : Nat.card f.ker = p ^ a := by
    have eq := f.ker.card_mul_index
    have fs : Function.Surjective f := ZMod.unitsMap_surjective _
    rw [Subgroup.index_ker, f.range_eq_top.mpr fs, Subgroup.card_top,
      Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
      Nat.card_eq_fintype_card (α := (ZMod (p ^ (a + 1)))ˣ),
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      Nat.totient_prime hp, Nat.totient_prime_pow_succ hp] at eq
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) eq
  change Function.Injective (f.comp H.subtype)
  apply (MonoidHom.ker_eq_bot_iff _).1
  apply le_antisymm _ bot_le
  intro g hg
  change f (g : (ZMod (p ^ (a + 1)))ˣ) = 1 at hg
  have coprime : (Nat.card H).Coprime (p ^ a) :=
    ((hp.coprime_iff_not_dvd.2 tame).symm).pow_right _
  have order : orderOf (g : (ZMod (p ^ (a + 1)))ˣ) = 1 :=
    Nat.eq_one_of_dvd_coprimes coprime (H.orderOf_dvd_natCard g.2)
      (hk ▸ f.ker.orderOf_dvd_natCard hg)
  exact Subgroup.mem_bot.2 (Subtype.ext (orderOf_eq_one_iff.1 order))

/-- A tame subgroup acts freely on nonzero residues at each positive
level below or equal to the original prime-power conductor. -/
theorem primePower_tame_mul_eq_self {p a d : ℕ} (hp : p.Prime)
    (hd : 0 < d) (le : d ≤ a + 1)
    (H : Subgroup (ZMod (p ^ (a + 1)))ˣ) (tame : ¬p ∣ Nat.card H)
    (g : H) (x : ZMod (p ^ d)) (hx : x ≠ 0)
    (fix : (ZMod.unitsMap (Nat.pow_dvd_pow p le) (g : (ZMod (p ^ (a + 1)))ˣ)
      : ZMod (p ^ d)) * x = x) : g = 1 := by
  let : NeZero (p ^ d) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p hd.ne') (ZMod p)
  let y : ZMod (p ^ d) := ZMod.unitsMap (Nat.pow_dvd_pow p le)
    (g : (ZMod (p ^ (a + 1)))ˣ)
  have annihilates : (y - 1) * x = 0 := by
    rw [sub_mul, one_mul, show y * x = x from fix, sub_self]
  have zero : f (y - 1) = 0 := by
    by_contra h
    let z := y - 1
    have eq : (z.val : ZMod p) = f z := by
      conv_rhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    have unit : IsUnit z := by
      rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_natCast_iff_not_dvd_pow hp hd,
        ← ZMod.natCast_eq_zero_iff, eq]
      exact h
    exact hx (unit.mul_left_cancel (annihilates.trans (mul_zero z).symm))
  have residue : f y = 1 := by rwa [map_sub, map_one, sub_eq_zero] at zero
  apply primePower_unitsMap_injective_on_tame hp H tame
  rw [map_one]
  apply Units.ext
  change (ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero a))
    (g : (ZMod (p ^ (a + 1)))ˣ) : ZMod p) = 1
  rw [← residue]
  change _ = ((ZMod.unitsMap (dvd_pow_self p hd.ne')
    (ZMod.unitsMap (Nat.pow_dvd_pow p le) (g : (ZMod (p ^ (a + 1)))ˣ))) : ZMod p)
  rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]

open NumberField Module

/-- The retained integral basis indexed by the residue classes outside
the image of the chosen section. -/
theorem primePower_exists_residueBasis {p a : ℕ} [hp : Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (s : ZMod (p ^ a) → ZMod (p ^ (a + 1)))
    (hs : ∀ x, ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) (s x) = x) :
    ∃ B : Basis {x : ZMod (p ^ (a + 1)) // x ∉ Set.range s} ℤ (𝓞 K),
      ∀ x, B x = root.toInteger ^ x.1.val := by
  classical
  let r := p ^ a
  let m := p ^ (a + 1)
  have rp : 0 < r := pow_pos hp.out.pos _
  have mp : 0 < m := pow_pos hp.out.pos _
  let : NeZero r := ⟨rp.ne'⟩
  let : NeZero m := ⟨mp.ne'⟩
  have mr : m = r * p := pow_succ p a
  let f := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod r)
  have red (x : ZMod m) : (f x).val = x.val % r := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact ZMod.val_natCast r x.val
  let digit (x : ZMod m) : Fin p :=
    ⟨x.val / r, (Nat.div_lt_iff_lt_mul rp).2 (by simpa [← mr, Nat.mul_comm p r] using x.val_lt)⟩
  let removed (i : Fin r) := digit (s (i.val : ZMod r))
  let value (i : Fin r) (j : Fin p) : ZMod m := ((i.val + j.val * r : ℕ) : ZMod m)
  have val (i : Fin r) (j : Fin p) : (value i j).val = i.val + j.val * r := by
    apply ZMod.val_natCast_of_lt
    rw [mr, Nat.mul_comm r p]
    have h : (j.val + 1) * r ≤ p * r := Nat.mul_le_mul_right r j.isLt
    rw [Nat.add_mul, one_mul] at h
    omega
  have fst (i : Fin r) (j : Fin p) : f (value i j) = (i.val : ZMod r) := by
    apply ZMod.val_injective r
    rw [red, val, Nat.add_mul_mod_self_right, ZMod.val_natCast_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
  have snd (i : Fin r) (j : Fin p) : digit (value i j) = j := by
    apply Fin.ext
    change (value i j).val / r = j.val
    rw [val, Nat.add_mul_div_right _ _ rp, Nat.div_eq_of_lt i.isLt, zero_add]
  have value_eq (x : ZMod m) : value ⟨(f x).val, (f x).val_lt⟩ (digit x) = x := by
    apply ZMod.val_injective m
    rw [val]
    change (f x).val + x.val / r * r = x.val
    rw [red, Nat.mul_comm]
    exact Nat.mod_add_div _ _
  have avoid (i : Fin r) (j : Fin p) :
      value i j ∉ Set.range s ↔ j ≠ removed i := by
    constructor
    · intro no eq
      apply no
      subst j
      refine ⟨(i.val : ZMod r), ?_⟩
      have h : f (s (i.val : ZMod r)) = (i.val : ZMod r) := hs _
      simpa only [h, ZMod.val_natCast_of_lt i.isLt, Fin.eta] using
        (value_eq (s (i.val : ZMod r))).symm
    · rintro ne ⟨x, hx⟩
      have h : x = (i.val : ZMod r) := by
        rw [← hs x, hx, fst]
      apply ne
      exact (snd i j).symm.trans (congrArg digit (hx.symm.trans (congrArg s h)))
  let E : (Σ i : Fin r, {j : Fin p // j ≠ removed i}) ≃ {x : ZMod m // x ∉ Set.range s} :=
    { toFun := fun x => ⟨value x.1 x.2.1, (avoid _ _).2 x.2.2⟩
      invFun := fun x => ⟨⟨(f x.1).val, (f x.1).val_lt⟩,
        ⟨digit x.1, (avoid _ _).1 (by rw [value_eq]; exact x.2)⟩⟩
      left_inv := by
        intro x
        obtain ⟨i,j⟩ := x
        change (⟨⟨(f (value i j.1)).val, _⟩, ⟨digit (value i j.1), _⟩⟩ :
          Σ i : Fin r, {j : Fin p // j ≠ removed i}) = ⟨i,j⟩
        apply Sigma.subtype_ext
        · apply Fin.ext
          change (f (value i j.1)).val = i.val
          rw [fst, ZMod.val_natCast_of_lt i.isLt]
        · exact snd i j.1
      right_inv := fun x => Subtype.ext (value_eq x.1) }
  obtain ⟨B, hB⟩ := primePower_exists_retainedBasis root removed
  refine ⟨B.reindex E, ?_⟩
  intro x
  obtain ⟨i, rfl⟩ := E.surjective x
  rw [Basis.reindex_apply, E.symm_apply_apply, hB]
  exact congrArg (root.toInteger ^ ·) (val i.1 i.2.1).symm

end PrimeFiltration
