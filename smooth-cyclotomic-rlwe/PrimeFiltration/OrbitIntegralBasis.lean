import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis

namespace PrimeFiltration

open Module
open scoped Classical

variable {G ι M : Type*} [Group G] [MulAction G ι] [Fintype ι]
    [AddCommGroup M]

/-- The submodule fixed by every member of a given family of linear
automorphisms. -/
def fixedIntegralSubmodule (act : G → M ≃ₗ[ℤ] M) : Submodule ℤ M where
  carrier := {x | ∀ g, act g x = x}
  zero_mem' g := map_zero (act g)
  add_mem' hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' n _ hx g := by rw [map_smul, hx g]

local notation "Orbit" => MulAction.orbitRel.Quotient G ι

/-- If a group permutes an integral basis, the integral fixed module has
one basis vector per orbit, obtained by summing the vectors in the orbit. -/
theorem exists_fixedIntegralOrbitBasis (act : G → M ≃ₗ[ℤ] M)
    (b : Basis ι ℤ M) (perm : ∀ g i, act g (b i) = b (g • i)) :
    ∃ B : Basis Orbit ℤ (fixedIntegralSubmodule act),
      ∀ o, (B o : M) = ∑ i : ι, if (⟦i⟧ : Orbit) = o then b i else 0 := by
  classical
  let tag (i : ι) : Orbit := Quotient.mk'' i
  have invariant (g : G) (i : ι) : tag (g • i) = tag i :=
    Quotient.eq''.2 ⟨g, rfl⟩
  have coord (g : G) (x : M) (i : ι) :
      b.equivFun (act g x) (g • i) = b.equivFun x i := by
    have key : (b.coord (g • i)).comp (act g).toLinearMap = b.coord i := by
      apply b.ext
      intro j
      change b.coord (g • i) (act g (b j)) = b.coord i (b j)
      rw [perm]
      simp [Basis.coord_apply, Finsupp.single_apply, (MulAction.injective g).eq_iff]
    exact LinearMap.congr_fun key x
  let pull : (Orbit → ℤ) →ₗ[ℤ] fixedIntegralSubmodule act := {
    toFun := fun f => ⟨b.equivFun.symm (fun i => f (tag i)), by
      intro g
      apply b.equivFun.injective
      ext i
      obtain ⟨j, rfl⟩ := MulAction.surjective g i
      rw [coord, b.equivFun.apply_symm_apply]
      exact congrArg f (invariant g j).symm⟩
    map_add' := by
      intro f g
      apply Subtype.ext
      exact b.equivFun.symm.map_add (f ∘ tag) (g ∘ tag)
    map_smul' := by
      intro r f
      apply Subtype.ext
      change b.equivFun.symm (r • (f ∘ tag)) = r • b.equivFun.symm (f ∘ tag)
      exact b.equivFun.symm.map_smul r (f ∘ tag) }
  have inj : Function.Injective pull := by
    intro f g eq
    funext o
    obtain ⟨i, rfl⟩ := Quotient.exists_rep o
    exact congrFun (b.equivFun.symm.injective (congrArg Subtype.val eq)) i
  have surj : Function.Surjective pull := by
    intro x
    let f : Orbit → ℤ := Quotient.lift (b.equivFun x.1) fun i j h => by
      obtain ⟨g, rfl⟩ := h
      have fix : act g x.1 = x.1 := x.2 g
      simpa only [fix] using coord g x.1 j
    refine ⟨f, Subtype.ext ?_⟩
    change b.equivFun.symm (fun i => b.equivFun x.1 i) = x.1
    exact b.equivFun.symm_apply_apply _
  let : Fintype Orbit := Fintype.ofFinite _
  let E := LinearEquiv.ofBijective pull ⟨inj, surj⟩
  refine ⟨(Pi.basisFun ℤ Orbit).map E, ?_⟩
  intro o
  rw [Basis.map_apply]
  change b.equivFun.symm (fun i => (Pi.basisFun ℤ Orbit) o (tag i)) = _
  rw [b.equivFun_symm_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : tag i = o
  · simp [Pi.basisFun_apply, tag, h]
  · simp [Pi.basisFun_apply, tag, h]

end PrimeFiltration
