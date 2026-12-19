import PrimeFiltration.PeriodImprovementIndependentCut

namespace PrimeFiltration.OneField

open QL Matrix NumberField Module

variable {n r : ℕ} {E J : Type} [Field E] [NumberField E]

noncomputable def periodReadTableau (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ J) :
    (Fin r → Fin n → ℚ) →ₗ[ℤ] (J → E) where
  toFun x i := θ.equivFun.symm (x (e.symm i))
  map_add' x y := funext fun i => θ.equivFun.symm.map_add (x (e.symm i)) (y (e.symm i))
  map_smul' k x := funext fun i => map_zsmul θ.equivFun.symm k (x (e.symm i))

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [Fintype J]

/-- Decoding commutes with the written intersection. Both sides are
additive groups in the actual period field. -/
theorem writtenImprovementCut_map (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (e : Fin r ≃ J) (X : Submodule ℤ (Fin r → Fin n → ℚ)) (ξ χ : Fin r → Fin n → ℚ)
    (z : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let read := periodReadTableau θ e
    let f := read ξ - (θ.equivFun.symm z) • read χ
    (writtenImprovementCut T X ξ χ z).map read =
      X.map read ⊓ LinearMap.ker ((dotProductBilin F F f).restrictScalars ℤ) := by
  intro T read f
  apply Submodule.ext
  intro x
  have kernel (w : Fin r → Fin n → ℚ) : w ∈ writtenImprovementCut T X ξ χ z ↔
      w ∈ X ∧ f ⬝ᵥ read w = 0 := by
    have h := writtenImprovementCut_mem hz pres size X ξ χ z w
    let decode (q : Fin r → Fin n → ℚ) := fun i => θ.equivFun.symm (q i)
    change _ ↔ w ∈ X ∧
      periodPlaneMap (decode ξ) (decode χ) *ᵥ decode w ∈ Submodule.span F {![θ.equivFun.symm z, 1]} at h
    rw [periodPlaneMap_span_iff] at h
    have eq (v : Fin r → Fin n → ℚ) : decode v = read v ∘ e := by
      funext i
      change θ.equivFun.symm (v i) = θ.equivFun.symm (v (e.symm (e i)))
      rw [e.symm_apply_apply]
    rw [eq ξ, eq χ, eq w] at h
    change _ ↔ w ∈ X ∧ (f ∘ e) ⬝ᵥ (read w ∘ e) = 0 at h
    rwa [periodDot_reindex e] at h
  change x ∈ Submodule.map read (writtenImprovementCut T X ξ χ z) ↔
    x ∈ X.map read ∧ f ⬝ᵥ x = 0
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h, dot⟩ := (kernel y).1 hy
    exact ⟨⟨y,h,rfl⟩,dot⟩
  · rintro ⟨⟨y,hy,rfl⟩,hd⟩
    exact ⟨y,(kernel y).2 ⟨hy,hd⟩,rfl⟩

end PrimeFiltration.OneField
