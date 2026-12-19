import PrimeFiltration.SmoothTotientTarget
import QL.P01.Absolute.Extension
import QL.Papers.P01.Weyl

namespace PrimeFiltration

open NumberField Module QL QL.P01

variable {F : Type} [Field F] [NumberField F] (L : Type) [Field L] [NumberField L]
    [Algebra F L] {r : ℕ} (U : HermitianLattice F (Fin r) ℂ)

omit [NumberField F] [NumberField L] in
/-- Intersecting an extended saturated module with the original carrier recovers it
integrally, including when the extension ramifies. -/
theorem mem_saturated_of_extend_iff (W : U.Saturated) {x : Fin r → F}
    (hx : x ∈ U.carrierModule) :
    atPlace (algebraMap F L) x ∈ extendMod L W.1 ↔ x ∈ W.1 := by
  refine ⟨fun h => W.2.mem x hx ?_, atPlace_mem_extendMod L⟩
  have span := Submodule.subset_span (R := L) h
  rw [span_extendMod] at span
  let f := Algebra.linearMap F L
  obtain ⟨g, inv⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap F L).injective)
  have mem := (mem_spanExt L).mp span g
  have eq : g ∘ atPlace (algebraMap F L) x = x := by
    funext i
    exact LinearMap.congr_fun inv (x i)
  exact eq ▸ mem

/-- Each canonical term after scalar extension descends to a unique canonical term.
Its intersection with the original input carrier gives the descended term. -/
theorem canonicalTerm_scalarDescent (V : (U.extend L).Saturated) (hV : IsTerm (U.extend L) V) :
    ∃! W : U.Saturated, IsTerm U W ∧
      ∀ x ∈ U.carrierModule, atPlace (algebraMap F L) x ∈ V.1 ↔ x ∈ W.1 := by
  obtain ⟨t, rfl⟩ := isTerm_iff_library.mp hV
  refine ⟨U.ge t, ⟨isTerm_iff_library.mpr ⟨t, rfl⟩, ?_⟩, ?_⟩
  · intro x hx
    rw [HermitianLattice.ge_extend]
    exact mem_saturated_of_extend_iff L U _ hx
  · intro W hW
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have h := (hW.2 x (W.2.le hx)).mpr hx
      rw [HermitianLattice.ge_extend] at h
      exact (mem_saturated_of_extend_iff L U _ (W.2.le hx)).mp h
    · intro hx
      apply (hW.2 x ((U.ge t).2.le hx)).mp
      rw [HermitianLattice.ge_extend]
      exact atPlace_mem_extendMod L hx

/-- Over the supplied integer bases, descent of a term is an inverse image under a single
integer matrix. Its columns depend only on the two input bases and the scalar inclusion. -/
theorem canonicalTerm_coordinateDescent {N M : ℕ}
    (b : Basis (Fin N) ℤ (U.carrierModule.restrictScalars ℤ))
    (c : Basis (Fin M) ℤ ((U.extend L).carrierModule.restrictScalars ℤ))
    (V : (U.extend L).Saturated) (term : IsTerm (U.extend L) V) :
    let lift (x : U.carrierModule) : (U.extend L).carrierModule :=
      ⟨atPlace (algebraMap F L) x.1, atPlace_mem_extendMod L x.2⟩
    let A : Matrix (Fin M) (Fin N) ℤ := fun j i => c.repr (lift (b i)) j
    ∃ W : U.Saturated, IsTerm U W ∧ ∀ z : Fin N → ℤ,
      (b.equivFun.symm z).1 ∈ W.1 ↔
        (c.equivFun.symm (A.mulVec z)).1 ∈ V.1 := by
  intro lift A
  obtain ⟨W, ⟨hW, descent⟩, _⟩ := canonicalTerm_scalarDescent L U V term
  refine ⟨W, hW, fun z => ?_⟩
  let f : (U.carrierModule.restrictScalars ℤ) →ₗ[ℤ] ((U.extend L).carrierModule.restrictScalars ℤ) :=
    { toFun := lift
      map_add' := fun x y => Subtype.ext (funext fun j => (algebraMap F L).map_add (x.1 j) (y.1 j))
      map_smul' := fun n x => Subtype.ext (funext fun j => map_zsmul (algebraMap F L) n (x.1 j)) }
  have eq : c.equivFun.symm (A.mulVec z) = f (b.equivFun.symm z) := by
    apply c.equivFun.injective
    rw [LinearEquiv.apply_symm_apply, b.equivFun_symm_apply, map_sum, map_sum]
    ext j
    simp [A, Matrix.mulVec, dotProduct, f, mul_comm]
    rfl
  rw [eq]
  exact (descent _ (b.equivFun.symm z).2).symm

end PrimeFiltration
