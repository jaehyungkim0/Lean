import PrimeFiltration.PeriodCodifferent
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

namespace PrimeFiltration.OneField

open NumberField Module

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}

private def periodIntegerInclusion (F : IntermediateField ℚ K) : 𝓞 F →+* 𝓞 K where
  toFun a := ⟨F.val (a : F), a.2.map F.val⟩
  map_one' := by ext; rfl
  map_mul' := by intro a b; ext; rfl
  map_zero' := by ext; rfl
  map_add' := by intro a b; ext; rfl

private noncomputable def periodFullResidueMap (hp : 2 < p) (hz : IsPrimitiveRoot ζ p) :
    𝓞 K →+* ZMod p := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let J : Ideal (𝓞 K) := Ideal.span {hz.toInteger - 1}
  letI : Finite (𝓞 K ⧸ J) := hz.finite_quotient_toInteger_sub_one (by omega)
  letI := Fintype.ofFinite (𝓞 K ⧸ J)
  have card : Fintype.card (𝓞 K ⧸ J) = p := by
    rw [← Nat.card_eq_fintype_card, hz.card_quotient_toInteger_sub_one,
      hz.norm_toInteger_sub_one_of_prime_ne_two' hp.ne', Int.natAbs_natCast]
  exact (ZMod.ringEquivOfPrime (𝓞 K ⧸ J) (Fact.out : p.Prime) card).symm.toRingHom.comp (Ideal.Quotient.mk J)

private theorem periodFullResidueMap_generator [NeZero p] (hp : 2 < p) (hz : IsPrimitiveRoot ζ p) :
    periodFullResidueMap hp hz hz.toInteger = 1 := by
  rw [← sub_eq_zero, ← map_one (periodFullResidueMap hp hz), ← map_sub]
  let J : Ideal (𝓞 K) := Ideal.span {hz.toInteger - 1}
  have zero : Ideal.Quotient.mk J (hz.toInteger - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  simp [periodFullResidueMap, J, zero]

/-- The character of reduction at `ζ - 1`, restricted to an intermediate field. -/
noncomputable def periodResidueMap (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (F : IntermediateField ℚ K) : 𝓞 F →+* ZMod p :=
  (periodFullResidueMap hp hz).comp (periodIntegerInclusion F)

theorem periodResidueMap_surjective (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (F : IntermediateField ℚ K) : Function.Surjective (periodResidueMap hp hz F) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro a
  obtain ⟨b,hb⟩ := ZMod.natCast_zmod_surjective a
  exact ⟨b,(map_natCast (periodResidueMap hp hz F) b).trans hb⟩

/-- The prime used for elementary modifications, with residue field of size p. -/
noncomputable def periodResiduePrime (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (F : IntermediateField ℚ K) : Ideal (𝓞 F) :=
  RingHom.ker (periodResidueMap hp hz F)

theorem periodResiduePrime_isMaximal (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (F : IntermediateField ℚ K) : (periodResiduePrime hp hz F).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (periodResidueMap_surjective hp hz F)

theorem periodResiduePrime_card (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (F : IntermediateField ℚ K) : Nat.card (𝓞 F ⧸ periodResiduePrime hp hz F) = p := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact (Nat.card_congr ((periodResidueMap hp hz F).quotientKerEquivOfSurjective
    (periodResidueMap_surjective hp hz F)).toEquiv).trans (Nat.card_eq_fintype_card.trans (ZMod.card p))

variable {n : ℕ} {F : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ F}
  {A : Fin n → Finset (ZMod p)}

/-- Reduction sends each written Gaussian period to the size of its exponent cell. -/
theorem periodResidueMap_basis (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (j : Fin n) (hj : IsIntegral ℤ (θ j)) :
    periodResidueMap hp hz F ⟨θ j,hj⟩ = ((A j).card : ZMod p) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have eq : periodIntegerInclusion F ⟨θ j,hj⟩ = ∑ e ∈ A j, hz.toInteger ^ e.val := by
    apply RingOfIntegers.coe_injective
    rw [map_sum]
    simp only [map_pow]
    exact pres.2.2.2 j
  change periodFullResidueMap hp hz (periodIntegerInclusion F ⟨θ j,hj⟩) = _
  rw [eq, map_sum]
  simp [map_pow, periodFullResidueMap_generator hp hz]

/-- Reduce one vector of integral period coefficients. -/
def writtenPeriodResidue {n : ℕ} (counts : Fin n → ℕ) (v : Fin n → ℤ) : ZMod p :=
  ∑ i, (v i : ZMod p) * (counts i : ZMod p)

theorem writtenPeriodResidue_spec (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (u : 𝓞 F) (c : Fin n → ℤ)
    (repr : ∑ j, (c j : ℚ) • θ j = (u : F)) :
    writtenPeriodResidue (p := p) (fun i => (A i).card) c = periodResidueMap hp hz F u := by
  have integ (j : Fin n) : IsIntegral ℤ (θ j) := by
    apply (isIntegral_algebraMap_iff (B := K)).mp
    change IsIntegral ℤ (θ j : K)
    rw [pres.2.2.2 j]
    exact IsIntegral.sum _ fun t _ => (hz.isIntegral (Fact.out : p.Prime).pos).pow t.val
  let basis (j : Fin n) : 𝓞 F := ⟨θ j,integ j⟩
  have read : u = ∑ j, c j • basis j := by
    apply RingOfIntegers.coe_injective
    rw [map_sum]
    simp only [map_zsmul]
    change (u : F) = ∑ x, c x • θ x
    simpa only [Rat.smul_def, Rat.cast_intCast, zsmul_eq_mul] using repr.symm
  rw [read, map_sum]
  simp only [zsmul_eq_mul, map_mul, map_intCast, writtenPeriodResidue]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun r => (c i : ZMod p) * r)
    (periodResidueMap_basis hp hz pres i (integ i)).symm

end PrimeFiltration.OneField
