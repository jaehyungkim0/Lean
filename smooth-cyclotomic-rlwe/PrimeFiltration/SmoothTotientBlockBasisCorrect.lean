import PrimeFiltration.SmoothTotientBlockInput
import PrimeFiltration.SmoothTotientChainReadout

namespace PrimeFiltration

open QL NumberField Module Matrix

set_option maxHeartbeats 1900000 in
/-- The rows actually emitted by the basis conversion form an integral basis of
the real carrier. Its integer matrix sends every original coordinate vector to
the coordinates of its block image in exactly this basis. -/
theorem blockBasisData_correct {M r k d : ℕ} [NeZero M] {F L K : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [IsCMField L] [Algebra F L] [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {M} ℚ K] {ξ : K} (root : IsPrimitiveRoot ξ M)
    (f : L →ₐ[ℚ] K) {u : L} (hu : u^2 = -1) (X : Submodule (𝓞 F) (Fin r → F))
    (b : Basis (Fin k) ℤ (X.restrictScalars ℤ)) (c : Basis (Fin d) ℤ (𝓞 L)) :
    let e := (root.powerBasis ℚ).basis
    let C := fun i => e.equivFun (f (c i : L))
    let data := fun j t => e.equivFun (f (algebraMap F L ((b j).val t)))
    let rows := blockCarrierGenerators M (e.equivFun (f u)) C data
    let Y := (cmRealModule hu (extendMod L X)).restrictScalars ℤ
    let g := blockCoordinates (r := r) e f
    let orig := fun j => blockCarrierRow M (e.equivFun (f u)) (e.equivFun 1) (data j)
    let A := carrierInclusion rows orig
    let out := blockBasisData M (e.equivFun (f u)) (e.equivFun 1) C data
    ∃ v : Basis (Fin (finrank ℤ (Submodule.span ℤ {y | y ∈ rows}))) ℤ Y,
      out.1 = List.ofFn (fun j => qcoord.symm (g (v j))) ∧ out.2 = List.ofFn (fun i => List.ofFn (A i)) ∧
      ∀ z : Fin k → ℤ, (v.equivFun.symm (A *ᵥ z)).val =
        cmBlockVector u (atPlace (algebraMap F L) (b.equivFun.symm z).val) := by
  intro e C data rows Y g orig A out
  have span := blockCarrierGenerators_span root f hu X b c
  obtain ⟨v,hv⟩ := carrierRows_basis Y g (blockCoordinates_injective e f) rows span
  refine ⟨v,?_,rfl,?_⟩
  · change List.ofFn (fun j => qcoord.symm (carrierRows rows j)) = _
    simp only [hv]
  let lift := ((cmBlockEquiv (ι := Fin r) hu).symm.toLinearMap.restrictScalars ℤ).comp
    ((Pi.algebraMap (Fin r) F L).restrictScalars ℤ)
  have image (j) : orig j = g (lift (b j : Fin r → F)) := by
    have h := blockCarrierRow_spec root f u 1 (atPlace (algebraMap F L) (b j : Fin r → F))
    rw [map_one,one_smul] at h
    exact h
  have mem (j) : orig j ∈ Submodule.span ℤ {y | y ∈ rows} := by
    rw [span,image]
    refine ⟨_,?_,rfl⟩
    change (cmBlockEquiv hu).symm _ ∈ cmRealModule hu (extendMod L X)
    rw [mem_cmRealModule_iff]
    change (cmBlockEquiv hu) ((cmBlockEquiv hu).symm _) ∈ _
    rw [LinearEquiv.apply_symm_apply]
    exact atPlace_mem_extendMod L (b j).property
  have basisImage (z) : g (v.equivFun.symm z : Y) = latticePoint (carrierRows rows) z := by
    change (g.comp Y.subtype) (v.equivFun.symm z) = _
    rw [v.equivFun_symm_apply,map_sum,latticePoint_apply]
    exact Finset.sum_congr rfl fun j _ => (map_zsmul _ _ _).trans (congrArg (z j • ·) (hv j))
  have source (z) : (g.comp lift) (b.equivFun.symm z : X.restrictScalars ℤ) = latticePoint orig z := by
    change ((g.comp lift).comp (X.restrictScalars ℤ).subtype) (b.equivFun.symm z) = _
    rw [b.equivFun_symm_apply,map_sum,latticePoint_apply]
    exact Finset.sum_congr rfl fun j _ => (map_zsmul _ _ _).trans (congrArg (z j • ·) (image j).symm)
  intro z
  apply blockCoordinates_injective e f
  exact (basisImage _).trans ((carrierInclusion_spec rows orig mem z).trans (source z).symm)

end PrimeFiltration
