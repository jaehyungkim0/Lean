import PrimeFiltration.PeriodImprovementCut
import PrimeFiltration.PeriodImprovementDrawSpec

namespace PrimeFiltration.OneField

open QL Matrix NumberField Module

variable {E I : Type} [Field E] [Fintype I]

/-- A cut is a strict descent if the sampled functional is nonzero on
one vector of the old subspace that the flag functional annihilates. -/
theorem periodCut_finrank_lt (J : Submodule E (I → E)) (ξ χ : I → E) (z : E)
    {x : I → E} (hx : x ∈ J) (hχ : χ ⬝ᵥ x = 0) (hξ : ξ ⬝ᵥ x ≠ 0)
    [FiniteDimensional E (I → E)] :
    finrank E ↥(J ⊓ LinearMap.ker (dotProductBilin E E (ξ-z • χ))) < finrank E J := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge inf_le_left
  intro h
  have killed := (h hx).2
  change (ξ-z • χ) ⬝ᵥ x = 0 at killed
  rw [sub_dotProduct, smul_dotProduct, hχ, smul_zero, sub_zero] at killed
  exact hξ killed

/-- A subspace of dimension at least two contains a nonzero vector
annihilated by the flag functional. -/
theorem periodCut_exists_kernel_vector (J : Submodule E (I → E)) (χ : I → E)
    (large : 2 ≤ finrank E J) [FiniteDimensional E (I → E)] :
    ∃ x ∈ J, x ≠ 0 ∧ χ ⬝ᵥ x = 0 := by
  let f : J →ₗ[E] E := (dotProductBilin E E χ).comp J.subtype
  have rank := LinearMap.finrank_range_add_finrank_ker f
  have r : finrank E (LinearMap.range f) ≤ 1 := by simpa using (LinearMap.range f).finrank_le
  have nontriv : 0 < finrank E (LinearMap.ker f) := by omega
  have nonzero : LinearMap.ker f ≠ ⊥ := by
    intro eq
    rw [eq, finrank_bot] at nontriv
    omega
  obtain ⟨x,hx,nz⟩ := (Submodule.ne_bot_iff _).1 nonzero
  exact ⟨x.1,x.2,fun e => nz (Subtype.ext e),hx⟩

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodReducedOnKernel_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (R : ℚ) (χ u ξ : Fin r → Fin n → ℚ) {x : Fin r → F}
    (hx : (fun i => θ.equivFun.symm (χ i)) ⬝ᵥ x = 0) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let S := writtenImprovementReduction p R T χ u ξ
    (fun i => θ.equivFun.symm (S.1 i)) ⬝ᵥ x = (fun i => θ.equivFun.symm (ξ i)) ⬝ᵥ x := by
  intro T S
  let z : Fin n → ℚ := fun i => (periodShearInteger (periodDotProduct T ξ u) i : ℚ)
  have eq : (fun i => θ.equivFun.symm (S.1 i)) =
      (fun i => θ.equivFun.symm (ξ i)) - θ.equivFun.symm z • (fun i => θ.equivFun.symm (χ i)) := by
    funext i
    change θ.equivFun.symm (ξ i-periodProduct T z (χ i)) = _
    rw [map_sub, decode_periodProduct hz pres size]
    rfl
  rw [eq, sub_dotProduct, smul_dotProduct, hx, smul_zero, sub_zero]

end PrimeFiltration.OneField
