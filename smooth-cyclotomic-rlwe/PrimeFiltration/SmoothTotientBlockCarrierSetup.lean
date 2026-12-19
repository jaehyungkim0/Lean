import PrimeFiltration.SmoothTotientBlockRows

namespace PrimeFiltration

open QL NumberField Module Matrix

/-- Assemble every product generator in the same flat coordinates as the real block Gram matrix. -/
noncomputable def blockCarrierGenerators {n r d k : ℕ} (M : ℕ) [NeZero M] (u : Fin n → ℚ)
    (C : Fin d → Fin n → ℚ) (X : Fin k → Fin r → Fin n → ℚ) :=
  (List.finRange d).flatMap fun i => List.ofFn fun j => blockCarrierRow M u (C i) (X j)

theorem blockCarrierGenerators_poly {Γ : Ctx} {M n r d k : Γ.ι → ℕ} [∀ i, NeZero (M i)]
    {u : ∀ i, Fin (n i) → ℚ} {C : ∀ i, Fin (d i) → Fin (n i) → ℚ}
    {X : ∀ i, Fin (k i) → Fin (r i) → Fin (n i) → ℚ}
    (hM : PolyU Γ M) (hn : PolyU Γ n) (hu : Poly Γ u) (hC : Poly Γ C) (hX : Poly Γ X) :
    Poly Γ fun i => blockCarrierGenerators (M i) (u i) (C i) (X i) := by
  have ids : Poly Γ fun i => List.finRange (d i) := (PolyEnum.un hC.enum_of_fun).list_finRange
  apply ids.list_flatMap
  apply Poly.ofFn_fun
  apply Poly.lam hX.enum_of_fun.weaken
  exact blockCarrierRow_poly hM.weaken.weaken hn.weaken.weaken hu.weaken.weaken
    (hC.weaken.weaken.app Poly.var.weaken) (hX.weaken.weaken.app Poly.var)

theorem blockCarrierGenerators_span {M r k d : ℕ} [NeZero M] {F L K : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [IsCMField L] [Algebra F L] [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {M} ℚ K] {ξ : K} (root : IsPrimitiveRoot ξ M)
    (f : L →ₐ[ℚ] K) {u : L} (hu : u^2 = -1) (X : Submodule (𝓞 F) (Fin r → F))
    (b : Basis (Fin k) ℤ (X.restrictScalars ℤ)) (c : Basis (Fin d) ℤ (𝓞 L)) :
    let e := (root.powerBasis ℚ).basis
    let C := fun i => e.equivFun (f (c i : L))
    let data := fun j t => e.equivFun (f (algebraMap F L ((b j).val t)))
    let rows := blockCarrierGenerators M (e.equivFun (f u)) C data
    Submodule.span ℤ {y | y ∈ rows} =
      ((cmRealModule hu (extendMod L X)).restrictScalars ℤ).map (blockCoordinates e f) := by
  intro e C data rows
  let g := blockCoordinates (r := r) e f
  let a (p : Fin d × Fin k) := cmBlockVector u ((c p.1 : L) • atPlace (algebraMap F L) (b p.2 : Fin r → F))
  have span : Submodule.span ℤ (Set.range a) = (cmRealModule hu (extendMod L X)).restrictScalars ℤ :=
    cmExtendedCarrier_span hu X b c
  rw [← span,Submodule.map_span,← Set.range_comp]
  congr 1
  ext y
  change y ∈ (List.finRange d).flatMap _ ↔ _
  simp only [List.mem_flatMap,List.mem_finRange,true_and,List.mem_ofFn,Set.mem_range,Function.comp_apply]
  have eq (i j) : blockCarrierRow M (e.equivFun (f u)) (C i) (data j) = g (a (i,j)) :=
    blockCarrierRow_spec root f u (c i) _
  exact ⟨fun ⟨i,j,h⟩ => ⟨(i,j),(eq i j).symm.trans h⟩,
    fun ⟨⟨i,j⟩,h⟩ => ⟨i,j,(eq i j).trans h⟩⟩

end PrimeFiltration
