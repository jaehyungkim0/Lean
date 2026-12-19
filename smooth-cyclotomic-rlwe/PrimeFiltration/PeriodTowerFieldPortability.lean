import PrimeFiltration.PeriodTowerDepth
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

namespace PrimeFiltration.OneField

open QL Module NumberField

variable {p n : ℕ} [Fact p.Prime] {K L : Type} [Field K] [Field L]
    [NumberField K] [NumberField L] [IsCyclotomicExtension {p} ℚ K] [IsCyclotomicExtension {p} ℚ L]
    {ζ : K} {ξ : L}

/-- The cyclotomic field isomorphism can be chosen to respect the two
primitive roots that interpret the same written exponent cells. -/
theorem periodCyclotomicEquiv (hz : IsPrimitiveRoot ζ p) (hx : IsPrimitiveRoot ξ p) :
    ∃ e : K ≃ₐ[ℚ] L, e ζ = ξ := by
  let b := hz.powerBasis ℚ
  let c := hx.powerBasis ℚ
  have irr := Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos
  have same : minpoly ℚ b.gen = minpoly ℚ c.gen := by
    rw [show b.gen = ζ from hz.powerBasis_gen ℚ, show c.gen = ξ from hx.powerBasis_gen ℚ]
    exact (hz.minpoly_eq_cyclotomic_of_irreducible irr).symm.trans (hx.minpoly_eq_cyclotomic_of_irreducible irr)
  refine ⟨b.equivOfMinpoly c same,?_⟩
  rw [← show b.gen = ζ from hz.powerBasis_gen ℚ, PowerBasis.equivOfMinpoly_gen]
  exact hx.powerBasis_gen ℚ

/-- Carry the ordered period presentation along a primitive-root
preserving field equivalence. -/
theorem periodPresentation_map (e : K ≃ₐ[ℚ] L) (roots : e ζ = ξ)
    (F : IntermediateField ℚ K) {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    (pres : IsPeriodPresentation ζ F θ A) :
    let E := F.map e.toAlgHom
    ∃ α : Basis (Fin n) ℚ E, IsPeriodPresentation ξ E α A ∧
      ∀ i, (α i : L) = e (θ i : K) := by
  intro E
  let equiv : F ≃ₐ[ℚ] E := F.equivMapOfInjective e.toAlgHom e.injective
  let α := θ.map equiv.toLinearEquiv
  refine ⟨α,⟨pres.1,pres.2.1,pres.2.2.1,?_⟩,fun _ => rfl⟩
  intro i
  change e (θ i : K) = period ξ (A i)
  rw [pres.2.2.2 i]
  unfold period
  rw [map_sum]
  simp only [map_pow,roots]

end PrimeFiltration.OneField
