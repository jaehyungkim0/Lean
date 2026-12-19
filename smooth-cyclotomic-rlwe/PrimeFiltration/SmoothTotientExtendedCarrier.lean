import PrimeFiltration.SmoothTotientWrittenHermitian
import QL.Algo.Field.Order.Products

namespace PrimeFiltration

open QL NumberField Module Matrix

/-- Products of the integral basis of the extension with the input carrier basis
generate the full extended carrier, including when neither carrier is free over its order. -/
theorem extendedCarrier_span {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    {r N d : ℕ} (X : Submodule (𝓞 F) (Fin r → F))
    (b : Basis (Fin N) ℤ (X.restrictScalars ℤ)) (c : Basis (Fin d) ℤ (𝓞 L)) :
    let row (p : Fin d × Fin N) := (c p.1 : L) • atPlace (algebraMap F L) (b p.2 : Fin r → F)
    Submodule.span ℤ (Set.range row) = (extendMod L X).restrictScalars ℤ := by
  intro row
  apply span_smul_eq_of_one (O := 𝓞 L) (A := L) (u := fun j => (c j : L))
    (v := fun j => atPlace (algebraMap F L) (b j : Fin r → F))
  · exact span_algebraMap_basis c
  · have h := congrArg (Submodule.map (X.restrictScalars ℤ).subtype) b.span_eq
    have hb : Submodule.span (𝓞 F) (Set.range fun j => (b j : Fin r → F)) = X := by
      apply span_eq_of_span_int
      simpa only [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype,
        Function.comp_def, Submodule.subtype_apply] using h
    apply Eq.trans _ (congrArg (extendMod L) hb)
    rw [extendMod_span, ← Set.range_comp]
    rfl

/-- Splitting these rows into two real blocks generates the exact restricted integral carrier. -/
theorem cmExtendedCarrier_span {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsCMField L] {u : L} (hu : u^2 = -1)
    {r N d : ℕ} (X : Submodule (𝓞 F) (Fin r → F))
    (b : Basis (Fin N) ℤ (X.restrictScalars ℤ)) (c : Basis (Fin d) ℤ (𝓞 L)) :
    let row (p : Fin d × Fin N) := cmBlockVector u ((c p.1 : L) • atPlace (algebraMap F L) (b p.2 : Fin r → F))
    Submodule.span ℤ (Set.range row) = (cmRealModule hu (extendMod L X)).restrictScalars ℤ := by
  intro row
  let f := ((cmBlockEquiv (ι := Fin r) hu).symm.restrictScalars ℤ).toLinearMap
  have h := congrArg (Submodule.map f) (extendedCarrier_span X b c)
  rw [Submodule.map_span, ← Set.range_comp] at h
  exact h

/-- Ambient coordinates of one extended row, written as its real and imaginary blocks. -/
noncomputable def cmExtendedEntry {n : ℕ} (M : ℕ) [NeZero M] (u c x : Fin n → ℚ) :=
  ambientParts M u (periodProduct (ambientProductTable M n) c x)

theorem cmExtendedEntry_poly {Γ : Ctx} {M n : Γ.ι → ℕ} [∀ i, NeZero (M i)]
    {u c x : ∀ i, Fin (n i) → ℚ} (hM : PolyU Γ M) (hn : PolyU Γ n)
    (hu : Poly Γ u) (hc : Poly Γ c) (hx : Poly Γ x) :
    Poly Γ fun i => cmExtendedEntry (M i) (u i) (c i) (x i) :=
  ambientParts_poly hM hn hu (periodProduct_poly (ambientProductTable_poly hM hn) hc hx)

theorem cmExtendedEntry_spec {M : ℕ} [NeZero M] {K L : Type} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {M} ℚ K] [Field L] [NumberField L] [IsCMField L]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (f : L →ₐ[ℚ] K) (u c x : L) :
    let b := (root.powerBasis ℚ).basis
    cmExtendedEntry M (b.equivFun (f u)) (b.equivFun (f c)) (b.equivFun (f x)) =
      (b.equivFun (f (cmRealCoord (c*x) : L)), b.equivFun (f (cmRealCoord (-u*(c*x)) : L))) := by
  intro b
  have h := decode_periodProduct_of_table (ambientProductTable_correct root) (b.equivFun (f c)) (b.equivFun (f x))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,← map_mul] at h
  have prod := congrArg b.equivFun h
  change b.equivFun (b.equivFun.symm _) = _ at prod
  rw [LinearEquiv.apply_symm_apply] at prod
  rw [cmExtendedEntry,prod]
  exact ambientParts_correct root f u (c*x)

end PrimeFiltration
