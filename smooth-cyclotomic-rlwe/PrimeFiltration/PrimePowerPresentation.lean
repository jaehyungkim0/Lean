import PrimeFiltration.PrimePowerTarget
import PrimeFiltration.PrimePowerOrbit
import PrimeFiltration.OrbitIntegralBasis
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.NumberTheory.Cyclotomic.Gal

namespace PrimeFiltration

open NumberField Module
open scoped Classical

/-- A chosen equivariant deletion determines exactly the retained
exponents for an integral orbit-sum presentation. -/
theorem primePower_presentationOfEquivariantSection {p a : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    (s : ZMod (p ^ a) → ZMod (p ^ (a + 1)))
    (hs : ∀ x, ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) (s x) = x)
    (s0 : s 0 = 0)
    (equivariant : ∀ (g : F.fixingSubgroup) x,
      s (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
        ((root.autToPow ℚ g.1 : (ZMod _)ˣ) : ZMod _) * x) =
        ((root.autToPow ℚ g.1 : (ZMod _)ˣ) : ZMod _) * s x) :
    ∃ (n : ℕ) (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1)))),
      IsPrimePowerPeriodPresentation ζ F θ cells ∧ PrimePowerMissingFibers cells ∧
        (∀ i, ∃ x : ZMod (p ^ (a + 1)), x ≠ 0 ∧
          (cells i : Set (ZMod (p ^ (a + 1)))) =
            Set.range (fun g : F.fixingSubgroup => ((root.autToPow ℚ g.1 : (ZMod _)ˣ) : ZMod _) * x)) ∧
        (∀ x, (∃ i, x ∈ cells i) ↔ x ∉ Set.range s) := by
  classical
  let m := p ^ (a + 1)
  let r := p ^ a
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  let G := F.fixingSubgroup
  let : Fintype G := Fintype.ofFinite _
  let ρ : G →* (ZMod m)ˣ := (root.autToPow ℚ).comp G.subtype
  let red := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod r)
  let : MulAction G (ZMod m) := MulAction.compHom (ZMod m) ρ
  have stable (g : G) (x : ZMod m) (hx : x ∉ Set.range s) : g • x ∉ Set.range s := by
    rintro ⟨y, hy⟩
    have eq := equivariant g⁻¹ y
    change s (red (ρ g⁻¹ : ZMod m) * y) = (ρ g⁻¹ : ZMod m) * s y at eq
    change s y = (ρ g : ZMod m) * x at hy
    rw [hy, ← mul_assoc, ← Units.val_mul, ← ρ.map_mul, inv_mul_cancel,
      map_one, Units.val_one, one_mul] at eq
    exact hx ⟨_, eq⟩
  let V : SubMulAction G (ZMod m) :=
    ⟨(Set.range s)ᶜ, fun g _ hx => stable g _ hx⟩
  let Ω := MulAction.orbitRel.Quotient G V
  let : Fintype V := Fintype.ofFinite _
  let : Fintype Ω := Fintype.ofFinite _
  obtain ⟨b, hb⟩ := primePower_exists_residueBasis root s hs
  let act (g : G) : 𝓞 K ≃ₗ[ℤ] 𝓞 K :=
    (RingOfIntegers.mapRingEquiv g.1.toRingEquiv).toAddEquiv.toIntLinearEquiv
  have perm (g : G) (x : V) : act g (b x) = b (g • x) := by
    rw [hb x, hb (g • x)]
    apply RingOfIntegers.coe_injective
    change g.1 (ζ ^ x.1.val) = ζ ^ (((ρ g : (ZMod m)ˣ) : ZMod m) * x.1).val
    rw [map_pow, ← root.autToPow_spec ℚ g.1, ← pow_mul, ZMod.val_mul,
      pow_eq_pow_mod _ root.pow_eq_one]
    rfl
  obtain ⟨B, hB⟩ := exists_fixedIntegralOrbitBasis (ι := V) act b perm
  let incl : 𝓞 F →+* 𝓞 K := RingOfIntegers.mapRingHom F.val.toRingHom
  let f : 𝓞 F →ₗ[ℤ] fixedIntegralSubmodule act := {
    toFun := fun x => ⟨incl x, by
      intro g
      apply RingOfIntegers.coe_injective
      exact g.2 (x : F)⟩
    map_add' := fun x y => Subtype.ext (map_add incl x y)
    map_smul' := fun r x => Subtype.ext (map_zsmul incl r x) }
  have fbij : Function.Bijective f := by
    constructor
    · intro x y eq
      apply RingOfIntegers.coe_injective
      apply Subtype.val_injective
      exact congrArg (fun z : fixedIntegralSubmodule act => ((z.1 : 𝓞 K) : K)) eq
    · intro x
      have hx : (x.1 : K) ∈ F := by
        rw [← IsGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
        intro g hg
        exact congrArg (fun z : 𝓞 K => (z : K)) (x.2 ⟨g, hg⟩)
      let y : F := ⟨x.1, hx⟩
      have hy : IsIntegral ℤ y := (isIntegral_algebraMap_iff (B := K)).1 x.1.2
      exact ⟨⟨y, hy⟩, Subtype.ext (RingOfIntegers.coe_injective rfl)⟩
  let e := LinearEquiv.ofBijective f fbij
  let bInt := (B.map e.symm).reindex (Fintype.equivFin Ω)
  let bRat := bInt.localizationLocalization ℚ (nonZeroDivisors ℤ) F
  let cells (i : Fin (Fintype.card Ω)) : Finset (ZMod m) :=
    (Finset.univ.filter fun x : V => (⟦x⟧ : Ω) = (Fintype.equivFin Ω).symm i).image Subtype.val
  refine ⟨_, bRat, cells, ⟨?_, ⟨bInt, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    let o := (Fintype.equivFin Ω).symm i
    have eq : incl (bInt i) = (B o : 𝓞 K) := by
      rw [show bInt i = e.symm (B o) by simp [bInt, o]]
      change (e (e.symm (B o))).1 = _
      rw [e.apply_symm_apply]
    change ((bRat i : F) : K) = _
    rw [show bRat i = (bInt i : F) from Basis.localizationLocalization_apply ..]
    change (incl (bInt i) : K) = _
    rw [eq, hB]
    unfold period
    rw [show cells i = _ from rfl, Finset.sum_image]
    · change (algebraMap (𝓞 K) K) (∑ x : V, if (⟦x⟧ : Ω) = o then b x else 0) = _
      rw [map_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      change (algebraMap (𝓞 K) K) (if (⟦x⟧ : Ω) = o then b x else 0) =
        if (⟦x⟧ : Ω) = o then ζ ^ x.1.val else 0
      split
      · simp only [hb x, map_pow]
        rfl
      · exact map_zero (algebraMap (𝓞 K) K)
    · exact fun _ _ _ _ h => Subtype.ext h
  · intro i
    exact (Basis.localizationLocalization_apply ..).symm
  · intro i j ne
    rw [Finset.disjoint_left]
    intro x hi hj
    obtain ⟨u, hU, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v, hV, eq⟩ := Finset.mem_image.mp hj
    have uv : v = u := Subtype.ext eq
    subst v
    have a := (Finset.mem_filter.mp hU).2
    have b := (Finset.mem_filter.mp hV).2
    exact ne ((Fintype.equivFin Ω).symm.injective (a.symm.trans b))
  · intro x
    refine ⟨s (red x), (hs _).symm, ?_⟩
    intro i mem
    obtain ⟨j, _, eq⟩ := Finset.mem_image.mp mem
    exact j.2 ⟨red x, eq.symm⟩
  · intro i
    let o := (Fintype.equivFin Ω).symm i
    obtain ⟨x, hx⟩ := Quotient.exists_rep o
    refine ⟨x.1, ?_, ?_⟩
    · intro h
      exact x.2 ⟨0, by simpa only [s0] using h.symm⟩
    · ext y
      change y ∈ cells i ↔ y ∈ Set.range _
      simp only [cells, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have ho : (⟦u⟧ : Ω) = ⟦x⟧ := hu.trans hx.symm
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact ho))
        exact ⟨g, congrArg Subtype.val hg⟩
      · rintro ⟨g, rfl⟩
        refine ⟨g • x, ?_, rfl⟩
        change (⟦g • x⟧ : Ω) = o
        rw [← hx]
        exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))

  · intro x
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
      exact v.2
    · intro hx
      let v : V := ⟨x, hx⟩
      exact ⟨Fintype.equivFin Ω ⟦v⟧, Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Equiv.symm_apply_apply _ _).symm⟩, rfl⟩⟩

/-- The orbit-sum presentation at a level where the fixing subgroup has
order prime to the conductor prime. -/
theorem primePower_exists_tamePresentation_with_orbits {p a : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    (tame : ¬p ∣ Nat.card F.fixingSubgroup) :
    ∃ (n : ℕ) (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1)))),
      IsPrimePowerPeriodPresentation ζ F θ cells ∧ PrimePowerMissingFibers cells ∧
        ∀ i, ∃ x : ZMod (p ^ (a + 1)), x ≠ 0 ∧
          (cells i : Set (ZMod (p ^ (a + 1)))) =
            Set.range (fun g : F.fixingSubgroup => ((root.autToPow ℚ g.1 : (ZMod _)ˣ) : ZMod _) * x) := by
  classical
  let m := p ^ (a + 1)
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let G := F.fixingSubgroup
  let : Fintype G := Fintype.ofFinite _
  let ρ : G →* (ZMod m)ˣ := (root.autToPow ℚ).comp G.subtype
  let red := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
  have card : IsUnit (Fintype.card G : ZMod m) := by
    rw [← Nat.card_eq_fintype_card, ZMod.isUnit_iff_coprime,
      Nat.coprime_pow_right_iff (Nat.succ_pos a), Nat.coprime_comm,
      hp.out.coprime_iff_not_dvd]
    exact tame
  obtain ⟨s, hs, s0, equivariant⟩ :=
    exists_equivariant_section red (ZMod.castHom_surjective _) ρ card
  obtain ⟨n, θ, cells, pres, missing, orbits, _⟩ :=
    primePower_presentationOfEquivariantSection root F s hs s0 equivariant
  exact ⟨n, θ, cells, pres, missing, orbits⟩

/-- Integral period presentation with an omitted exponent in every fiber. -/
theorem primePower_exists_tamePresentation {p a : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    (tame : ¬p ∣ Nat.card F.fixingSubgroup) :
    ∃ (n : ℕ) (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1)))),
      IsPrimePowerPeriodPresentation ζ F θ cells ∧ PrimePowerMissingFibers cells := by
  obtain ⟨n, θ, cells, pres, missing, _⟩ := primePower_exists_tamePresentation_with_orbits root F tame
  exact ⟨n, θ, cells, pres, missing⟩

end PrimeFiltration
