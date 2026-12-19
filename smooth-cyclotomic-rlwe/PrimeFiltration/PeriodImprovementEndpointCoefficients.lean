import PrimeFiltration.PeriodImprovementEndpointRank
import PrimeFiltration.PeriodImprovementEndpointDegree

namespace PrimeFiltration.OneField

open QL Matrix NumberField Module

/-- On the chosen line, the rationally computed field functional recovers
the scalar coefficient of each vector. A sum of squares avoids selecting
a nonzero coordinate. -/
noncomputable def writtenLineCoefficient {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (y : Fin r → Fin n → ℚ) : (Fin r → Fin n → ℚ) →ₗ[ℤ] (Fin n → ℚ) :=
  ((periodRegular T (periodInverse T (periodDotProduct T y y))).mulVecLin.restrictScalars ℤ).comp
    (periodWrittenDot T y)

noncomputable def writtenLineCoefficients {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (y : Fin r → Fin n → ℚ) :
    Submodule ℤ (Fin n → ℚ) :=
  X.map (writtenLineCoefficient T y)

theorem writtenLineCoefficient_apply {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (y x : Fin r → Fin n → ℚ) :
    writtenLineCoefficient T y x =
      periodProduct T (periodInverse T (periodDotProduct T y y)) (periodDotProduct T y x) := by
  simp [writtenLineCoefficient, periodWrittenDot_apply, periodProduct]

theorem writtenLineCoefficients_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {X : ∀ i, Submodule ℤ (Fin (r i) → Fin (n i) → ℚ)} {y : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hX : Poly Γ X) (fg : ∀ i, (X i).FG)
    (hy : Poly Γ y) : Poly Γ fun i => writtenLineCoefficients (T i) (X i) (y i) := by
  let Δ := Γ.all fun i => Fin (r i) → Fin (n i) → ℚ
  have zero : Poly Γ fun i => (0 : Fin (n i) → ℚ) :=
    Poly.lam (PolyEnum.fin hn) (Poly.const 0)
  have a := periodInverse_poly hT (periodDotProduct_poly hn hr hT hy hy)
  have x : Poly Δ fun i => i.2.1 := Poly.var
  have out := periodProduct_poly hT.weaken a.weaken
    (periodDotProduct_poly hn.weaken hr.weaken hT.weaken hy.weaken x)
  exact Poly.zmap zero hX (out.congr fun i => (writtenLineCoefficient_apply _ _ _).symm) fg

variable {n r p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}
    {I : Type} [Fintype I]

theorem writtenLineCoefficients_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (e : Fin r ≃ I) (v : Place E)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (y : Fin r → Fin n → ℚ)
    (nonzero : periodReadTableau θ e y ≠ 0)
    (J : FractionalIdealOf E)
    (decoded : X.map (periodReadTableau θ e) =
      (idealLine J (periodReadTableau θ e y)).restrictScalars ℤ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    (writtenLineCoefficients T X y).map (θ.equivFun.symm.restrictScalars ℤ).toLinearMap =
      NumberFields.grp J := by
  intro T
  let read := periodReadTableau θ e
  let u := read y
  have decodeDot (a b : Fin r → Fin n → ℚ) :
      θ.equivFun.symm (periodDotProduct T a b) = read a ⬝ᵥ read b := by
    have h := decode_periodDotProduct hz pres size a b
    have eq (w : Fin r → Fin n → ℚ) : (fun i => θ.equivFun.symm (w i)) = read w ∘ e := by
      funext i
      change θ.equivFun.symm (w i) = θ.equivFun.symm (w (e.symm (e i)))
      rw [e.symm_apply_apply]
    rwa [eq a, eq b, periodDot_reindex] at h
  have nrm : u ⬝ᵥ u ≠ 0 := by
    intro zero
    have h := congrArg v zero
    rw [map_dotProduct, map_zero] at h
    have each : ∀ i, v (u i) * v (u i) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v (u j)))).1 h _ (Finset.mem_univ i)
    apply nonzero
    funext i
    apply v.injective
    rw [Pi.zero_apply, map_zero]
    exact mul_self_eq_zero.1 (each i)
  have eval {x : Fin r → Fin n → ℚ} {c : E} (line : read x = c • u) :
      θ.equivFun.symm (writtenLineCoefficient T y x) = c := by
    have nz : periodDotProduct T y y ≠ 0 := fun h => nrm
      ((decodeDot y y).symm.trans (h ▸ θ.equivFun.symm.map_zero))
    rw [writtenLineCoefficient_apply, decode_periodProduct hz pres size, decode_periodInverse hz pres size _ nz,
      decodeDot, decodeDot, line, dotProduct_smul, smul_eq_mul]
    change (u ⬝ᵥ u)⁻¹*(c*(u ⬝ᵥ u)) = c
    field_simp
  ext c
  constructor
  · rintro ⟨a,⟨x,hx,rfl⟩,rfl⟩
    have hx' : read x ∈ idealLine J u := by
      have mem : read x ∈ X.map read := ⟨x,hx,rfl⟩
      rwa [decoded] at mem
    obtain ⟨b,hb,h⟩ := hx'
    change θ.equivFun.symm (writtenLineCoefficient T y x) ∈ J
    rwa [eval h.symm]
  · intro hc
    have mem : c • u ∈ X.map read := by
      rw [decoded]
      exact smul_mem_idealLine hc u
    obtain ⟨x,hx,eq⟩ := mem
    exact ⟨writtenLineCoefficient T y x,⟨x,hx,rfl⟩,eval eq⟩

end PrimeFiltration.OneField
