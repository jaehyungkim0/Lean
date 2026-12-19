import PrimeFiltration.SmoothTotientPowerCoordinates
import PrimeFiltration.SmoothTotientTarget

namespace PrimeFiltration

open QL Module Matrix

/-- Matrix of a conductor automorphism in the written ambient power basis. -/
noncomputable def ambientAction (m n g : ℕ) [NeZero m] : Matrix (Fin n) (Fin n) ℚ :=
  of fun i j => reducedPower m n (g*j.val) i

theorem ambientAction_correct {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (σ : K ≃ₐ[ℚ] K) :
    let b := (root.powerBasis ℚ).basis
    ambientAction m (root.powerBasis ℚ).dim ((IsCyclotomicExtension.Rat.galEquivZMod m K σ).val.val) =
      LinearMap.toMatrix b b σ.toLinearMap := by
  let b := root.powerBasis ℚ
  have powers (i : Fin b.dim) : b.basis i = ζ^i.val := by
    rw [b.basis_eq_pow, show b.gen = ζ from root.powerBasis_gen ℚ]
  ext i j
  rw [LinearMap.toMatrix_apply]
  change reducedPower m b.dim _ i = b.basis.repr (σ (b.basis j)) i
  rw [powers, map_pow, IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m K σ root.pow_eq_one,
    ← pow_mul, reducedPower_correct root b.basis powers]
  rfl

theorem ambientAction_poly {Γ : Ctx} {m n g : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hg : Poly Γ g) :
    Poly Γ fun x => ambientAction (m x) (n x) (g x) := by
  let e := PolyEnum.fin hn
  apply Poly.lam e
  apply Poly.lam e.weaken
  exact (reducedPower_poly hm.weaken.weaken hn.weaken.weaken
    (hg.weaken.weaken.nat_mul Poly.var.fin_val)).app Poly.var.weaken

/-- The equations for the listed exponents cut out exactly the caller's fixed field. -/
theorem mem_fixedField_iff_ambientAction {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (gens : List (ZMod m)ˣ) (x : K) :
    let b := root.powerBasis ℚ
    x ∈ cyclotomicFixedField K gens ↔ ∀ g ∈ gens,
      ambientAction m b.dim g.val.val *ᵥ b.basis.equivFun x = b.basis.equivFun x := by
  let b := root.powerBasis ℚ
  let e := IsCyclotomicExtension.Rat.galEquivZMod m K
  let H := MulAction.stabilizer (K ≃ₐ[ℚ] K) x
  have fixed (g : (ZMod m)ˣ) :
      ambientAction m b.dim g.val.val *ᵥ b.basis.equivFun x = b.basis.equivFun x ↔ e.symm g ∈ H := by
    have mat := ambientAction_correct root (e.symm g)
    change ambientAction m b.dim (e (e.symm g)).val.val = _ at mat
    rw [e.apply_symm_apply] at mat
    rw [mat]
    change LinearMap.toMatrix b.basis b.basis _ *ᵥ b.basis.repr x = b.basis.equivFun x ↔ _
    rw [LinearMap.toMatrix_mulVec_repr]
    exact b.basis.equivFun.injective.eq_iff
  rw [cyclotomicFixedField, IntermediateField.mem_fixedField_iff]
  constructor
  · intro h g hg
    apply (fixed g).mpr
    apply h
    change e (e.symm g) ∈ Subgroup.closure _
    rw [e.apply_symm_apply]
    exact Subgroup.subset_closure hg
  · intro h σ hσ
    have incl : Subgroup.closure {u | u ∈ gens} ≤ H.comap e.symm.toMonoidHom :=
      (Subgroup.closure_le (K := H.comap e.symm.toMonoidHom)).mpr fun g hg => (fixed g).mp (h g hg)
    have mem := incl (show e σ ∈ Subgroup.closure _ from hσ)
    change e.symm (e σ) ∈ H at mem
    rwa [e.symm_apply_apply] at mem

end PrimeFiltration
