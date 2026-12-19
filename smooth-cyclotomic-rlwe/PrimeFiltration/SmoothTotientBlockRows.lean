import PrimeFiltration.SmoothTotientCarrierBasis
import PrimeFiltration.SmoothTotientHermitianFieldData

namespace PrimeFiltration

open QL NumberField Module Matrix

/-- One product generator of the real block carrier, flattened into rational coordinates. -/
noncomputable def blockCarrierRow {n r : ℕ} (M : ℕ) [NeZero M] (u c : Fin n → ℚ)
    (x : Fin r → Fin n → ℚ) :=
  let parts j := cmExtendedEntry M u c (x j)
  qcoord (Fin.append (fun j => (parts j).1) (fun j => (parts j).2))

theorem blockCarrierRow_poly {Γ : Ctx} {M n r : Γ.ι → ℕ} [∀ i, NeZero (M i)]
    {u c : ∀ i, Fin (n i) → ℚ} {x : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hM : PolyU Γ M) (hn : PolyU Γ n) (hu : Poly Γ u) (hc : Poly Γ c) (hx : Poly Γ x) :
    Poly Γ fun i => blockCarrierRow (M i) (u i) (c i) (x i) := by
  let e := hx.enum_of_fun
  let Δ := Γ.all fun i => Fin (r i)
  let h : Poly Δ fun z => cmExtendedEntry (M z.1) (u z.1) (c z.1) (x z.1 z.2.1) := cmExtendedEntry_poly hM.weaken hn.weaken hu.weaken hc.weaken (hx.weaken.app Poly.var)
  exact Poly.qcoord ((Poly.lam e h.fst).fin_append (Poly.lam e h.snd))

/-- Flatten the actual real carrier using the same ambient power basis and block order. -/
noncomputable def blockCoordinates {n r : ℕ} {K L : Type} [Field K] [Algebra ℚ K] [Field L] [NumberField L]
    (b : Basis (Fin n) ℚ K) (f : L →ₐ[ℚ] K) :
    ((Fin r ⊕ Fin r) → maximalRealSubfield L) →ₗ[ℤ] (Fin (QCoord.dim (Fin (r+r) → Fin n → ℚ)) → ℚ) :=
  let e := (f.comp (IsScalarTower.toAlgHom ℚ (maximalRealSubfield L) L)).toLinearMap
  let h := LinearMap.pi fun j : Fin (r+r) => b.equivFun.toLinearMap.comp
    (e.comp (LinearMap.proj (finSumFinEquiv.symm j)))
  (qcoord.toLinearMap.comp h).restrictScalars ℤ

theorem blockCoordinates_injective {n r : ℕ} {K L : Type} [Field K] [Algebra ℚ K] [Field L] [NumberField L]
    (b : Basis (Fin n) ℚ K) (f : L →ₐ[ℚ] K) : Function.Injective ⇑(blockCoordinates (r := r) b f) := by
  intro x y eq
  change qcoord (fun k : Fin (r+r) => b.equivFun (f (x (finSumFinEquiv.symm k) : L))) =
    qcoord (fun k : Fin (r+r) => b.equivFun (f (y (finSumFinEquiv.symm k) : L))) at eq
  have h := (qcoord (V := Fin (r+r) → Fin n → ℚ)).injective eq
  funext j
  have hj := b.equivFun.injective (congrFun h (finSumFinEquiv j))
  simp only [Equiv.symm_apply_apply] at hj
  exact Subtype.ext (f.injective hj)

theorem blockCarrierRow_spec {M r : ℕ} [NeZero M] {K L : Type} [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {M} ℚ K] [Field L] [NumberField L] [IsCMField L]
    {ξ : K} (root : IsPrimitiveRoot ξ M) (f : L →ₐ[ℚ] K) (u c : L) (x : Fin r → L) :
    let b := (root.powerBasis ℚ).basis
    blockCarrierRow M (b.equivFun (f u)) (b.equivFun (f c)) (fun j => b.equivFun (f (x j))) =
      blockCoordinates b f (cmBlockVector u (c • x)) := by
  intro b
  let parts (j : Fin r) := cmExtendedEntry M (b.equivFun (f u)) (b.equivFun (f c)) (b.equivFun (f (x j)))
  change qcoord (Fin.append (fun j => (parts j).1) (fun j => (parts j).2)) =
    qcoord (fun j : Fin (r+r) => b.equivFun (f (cmBlockVector u (c • x) (finSumFinEquiv.symm j) : L)))
  congr 1
  funext j
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left,finSumFinEquiv_symm_apply_castAdd]
    exact congrArg Prod.fst (cmExtendedEntry_spec root f u c (x j))
  | right j =>
    rw [Fin.append_right,finSumFinEquiv_symm_apply_natAdd]
    exact congrArg Prod.snd (cmExtendedEntry_spec root f u c (x j))

end PrimeFiltration
