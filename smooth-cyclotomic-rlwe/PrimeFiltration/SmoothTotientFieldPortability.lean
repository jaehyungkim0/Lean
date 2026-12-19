import PrimeFiltration.SmoothTotientFixedCoordinates
import PrimeFiltration.PeriodFieldLatticeMap

namespace PrimeFiltration

open QL Module NumberField

variable {m : ℕ} [NeZero m] {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [IsCyclotomicExtension {m} ℚ K] [IsCyclotomicExtension {m} ℚ L] {ζ : K} {ξ : L}

/-- Changing the ambient presentation while preserving the primitive root
preserves all written power coordinates. -/
theorem cyclotomicEquiv_exists (root : IsPrimitiveRoot ζ m) (top : IsPrimitiveRoot ξ m) :
    ∃ e : K ≃ₐ[ℚ] L, e ζ = ξ := by
  let b := root.powerBasis ℚ
  let c := top.powerBasis ℚ
  have irr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)
  have same : minpoly ℚ b.gen = minpoly ℚ c.gen := by
    rw [show b.gen = ζ from root.powerBasis_gen ℚ, show c.gen = ξ from top.powerBasis_gen ℚ]
    exact (root.minpoly_eq_cyclotomic_of_irreducible irr).symm.trans (top.minpoly_eq_cyclotomic_of_irreducible irr)
  refine ⟨b.equivOfMinpoly c same,?_⟩
  rw [← show b.gen = ζ from root.powerBasis_gen ℚ, PowerBasis.equivOfMinpoly_gen]
  exact top.powerBasis_gen ℚ

theorem cyclotomicPowerCoords_transport (root : IsPrimitiveRoot ζ m) (top : IsPrimitiveRoot ξ m)
    (e : K ≃ₐ[ℚ] L) (roots : e ζ = ξ) (x : K) :
    ambientPowerCoords root x = ambientPowerCoords top (e x) := by
  let b := root.powerBasis ℚ
  let c := top.powerBasis ℚ
  have size : b.dim = c.dim := b.finrank.symm.trans (e.toLinearEquiv.finrank_eq.trans c.finrank)
  have map : (b.basis.map e.toLinearEquiv).reindex (finCongr size) = c.basis := by
    ext i
    simp only [Basis.reindex_apply, Basis.map_apply, AlgEquiv.coe_toLinearEquiv,
      PowerBasis.basis_eq_pow, show b.gen = ζ from root.powerBasis_gen ℚ,
      show c.gen = ξ from top.powerBasis_gen ℚ, map_pow, roots]
    rfl
  have repr (i : Fin b.dim) : b.basis.repr x i = c.basis.repr (e x) (Fin.cast size i) := by
    rw [← map, Basis.repr_reindex_apply, Basis.map_repr]
    simp only [LinearEquiv.trans_apply, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [show e.toLinearEquiv.symm (e x) = x from e.symm_apply_apply x]
  unfold ambientPowerCoords
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using size
  · intro j ha hb
    simp only [List.getElem_ofFn]
    exact repr ⟨j,by simpa only [List.length_ofFn] using ha⟩

theorem cyclotomicFixedField_transport (root : IsPrimitiveRoot ζ m) (top : IsPrimitiveRoot ξ m)
    (e : K ≃ₐ[ℚ] L) (roots : e ζ = ξ) (gs : List (ZMod m)ˣ) :
    (cyclotomicFixedField K gs).map e.toAlgHom = cyclotomicFixedField L gs := by
  let g := IsCyclotomicExtension.Rat.galEquivZMod m K
  let h := IsCyclotomicExtension.Rat.galEquivZMod m L
  have commute (u : (ZMod m)ˣ) :
      (h.symm u).toAlgHom.comp e.toAlgHom = e.toAlgHom.comp (g.symm u).toAlgHom := by
    apply (root.powerBasis ℚ).algHom_ext
    rw [root.powerBasis_gen ℚ]
    change h.symm u (e ζ) = e (g.symm u ζ)
    rw [roots, IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m L _ top.pow_eq_one,
      IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m K _ root.pow_eq_one,
      h.apply_symm_apply,g.apply_symm_apply,map_pow,roots]
  have mem (y : K) : e y ∈ cyclotomicFixedField L gs ↔ y ∈ cyclotomicFixedField K gs := by
    unfold cyclotomicFixedField
    rw [IntermediateField.mem_fixedField_iff, IntermediateField.mem_fixedField_iff]
    constructor
    · intro z σ hs
      let τ := h.symm (g σ)
      have hit : τ ∈ h.comapSubgroup (Subgroup.closure {u | u ∈ gs}) := by
        change h (h.symm (g σ)) ∈ Subgroup.closure {u | u ∈ gs}
        rwa [h.apply_symm_apply]
      apply e.injective
      have eq := congrArg (fun f : K →ₐ[ℚ] L => f y) (commute (g σ))
      have eq' : τ (e y) = e (σ y) := by simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, g.symm_apply_apply] using eq
      exact eq'.symm.trans (z τ hit)
    · intro z τ ht
      let σ := g.symm (h τ)
      have hit : σ ∈ g.comapSubgroup (Subgroup.closure {u | u ∈ gs}) := by
        change g (g.symm (h τ)) ∈ Subgroup.closure {u | u ∈ gs}
        rwa [g.apply_symm_apply]
      have eq := congrArg (fun f : K →ₐ[ℚ] L => f y) (commute (h τ))
      have eq' : τ (e y) = e (σ y) := by simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h.symm_apply_apply] using eq
      exact eq'.trans (congrArg e (z σ hit))
  ext y
  obtain ⟨z,rfl⟩ := e.surjective y
  rw [mem]
  exact ⟨fun ⟨a,ha,eq⟩ => (e.injective eq) ▸ ha, fun ha => ⟨z,ha,rfl⟩⟩

end PrimeFiltration
