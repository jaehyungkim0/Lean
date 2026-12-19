import PrimeFiltration.SmoothTotientTermEquivalence
import PrimeFiltration.SmoothTotientDescentRows

namespace PrimeFiltration

open QL QL.P01 NumberField Module Matrix

private theorem writeGenerators {F : Type} [Field F] [NumberField F] {r N : ℕ}
    (U : HermitianLattice F (Fin r) ℂ) (b : Basis (Fin N) ℤ (U.carrierModule.restrictScalars ℤ))
    (W : U.Saturated) (term : List (Fin N → ℤ))
    (rep : ∀ z, z ∈ Submodule.span ℤ {t | t ∈ term} ↔ (b.equivFun.symm z).val ∈ W.val) :
    W.val.restrictScalars ℤ = Submodule.span ℤ
      {x | ∃ row ∈ term.map List.ofFn, x = ∑ i : Fin N, row.getD i.val 0 • (b i : Fin r → F)} := by
  let X := U.carrierModule.restrictScalars ℤ
  let f := X.subtype.comp b.equivFun.symm.toLinearMap
  have e : W.val.restrictScalars ℤ = (Submodule.span ℤ {t | t ∈ term}).map f := by
    ext x
    constructor
    · intro hx
      let y : X := ⟨x,W.property.le hx⟩
      exact ⟨b.equivFun y,(rep _).mpr (by simpa using hx),by simp [f,y]⟩
    · rintro ⟨z,hz,rfl⟩
      exact (rep z).mp hz
  rw [e,Submodule.map_span]
  apply congrArg (Submodule.span ℤ)
  have dec (z : Fin N → ℤ) : f z = ∑ i, (List.ofFn z).getD i.val 0 • (b i : Fin r → F) := by
    change X.subtype (b.equivFun.symm z) = _
    rw [Basis.equivFun_symm_apply,map_sum]
    simp
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,dec z⟩
  · rintro ⟨_,hr,eq⟩
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact ⟨z,hz,(dec z).trans eq.symm⟩

/-- Read out every term of a certified real chain through a single integer inclusion. -/
theorem hermitianChainReadout {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsCMField L] {r N D : ℕ} {u : L} (hu : u^2 = -1) (U : HermitianLattice F (Fin r) ℂ)
    (G : Matrix (Fin r) (Fin r) L) (over : ∀ w, (U.extend L).metric.gram w = G.map w)
    (b : Basis (Fin N) ℤ (U.carrierModule.restrictScalars ℤ))
    (A : Matrix (Fin D) (Fin N) ℤ) (out : List (List (Fin D → ℤ))) :
    let R := cmRealLattice hu (U.extend L) G over
    ∀ (chain : List {V : R.Saturated // R.IsTerm V}), chain.Pairwise (· < ·) → (∀ V, V ∈ chain) →
      List.Forall₂ (fun rows (V : {V : R.Saturated // R.IsTerm V}) => ∀ z,
        A *ᵥ z ∈ Submodule.span ℤ {t | t ∈ rows} ↔
          cmBlockVector u (atPlace (algebraMap F L) (b.equivFun.symm z).val) ∈ V.val.val) out chain →
      IsFiltrationInBasis U b (out.map fun rows => (descentRows A rows).map List.ofFn) := by
  intro R chain sorted all rep
  let e := (extendedTermsEquiv (L := L) U).trans (cmTermsEquiv hu (U.extend L) G over)
  let read (V : {V : R.Saturated // R.IsTerm V}) := (e.symm V).val
  refine ⟨chain.map read,?_,?_,?_⟩
  · apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply rep.imp
    intro rows V h
    refine ⟨fun row hr => ?_,writeGenerators U b (read V) _ ?_⟩
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
      exact List.length_ofFn
    · intro z
      rw [descentRows_spec,h]
      have h := hermitianTermsEquiv_mem hu U G over (e.symm V) (b.equivFun.symm z).property
      change _ ∈ (e (e.symm V)).val.val ↔ _ at h
      rwa [e.apply_symm_apply] at h
  · apply List.pairwise_map.mpr
    exact sorted.imp fun {a b} lt => e.symm.strictMono lt
  · intro W
    constructor
    · intro mem
      obtain ⟨V,_,rfl⟩ := List.mem_map.mp mem
      exact isTerm_iff_library.mpr (e.symm V).property
    · intro hW
      let w : {W : U.Saturated // U.IsTerm W} := ⟨W,isTerm_iff_library.mp hW⟩
      exact List.mem_map.mpr ⟨e w,all _,congrArg Subtype.val (e.symm_apply_apply w)⟩

end PrimeFiltration
