import PrimeFiltration.SmoothTotientDescentRows
import PrimeFiltration.SmoothTotientExtendedCarrier

namespace PrimeFiltration

open QL Module Matrix

/-- The canonical basis of a carrier supplied by a generating list in rational coordinates. -/
noncomputable abbrev carrierRows {s : ℕ} (Y : List (Fin s → ℚ)) :=
  zgen (Submodule.span ℤ {y | y ∈ Y})

/-- Integer inclusion columns for vectors in the supplied carrier. -/
noncomputable def carrierInclusion {s N : ℕ} (Y : List (Fin s → ℚ)) (X : Fin N → Fin s → ℚ) :=
  (of fun j => intSolve (carrierRows Y) (X j))ᵀ

theorem carrierRows_poly {Γ : Ctx} {s : Γ.ι → ℕ} {Y : ∀ i, List (Fin (s i) → ℚ)}
    (hs : PolyU Γ s) (hY : Poly Γ Y) : Poly Γ fun i => carrierRows (Y i) := by
  apply Poly.zgen
  exact Poly.zspan_list (Poly.pi_zero (PolyEnum.fin hs) (QL.Poly.const 0)) hY

theorem carrierInclusion_poly {Γ : Ctx} {s N : Γ.ι → ℕ} {Y : ∀ i, List (Fin (s i) → ℚ)}
    {X : ∀ i, Fin (N i) → Fin (s i) → ℚ} (hs : PolyU Γ s) (hY : Poly Γ Y) (hX : Poly Γ X) :
    Poly Γ fun i => carrierInclusion (Y i) (X i) := by
  let rows := carrierRows_poly hs hY
  apply Poly.transpose rows.enum_of_fun
  apply Poly.lam hX.enum_of_fun
  exact Poly.intSolve rows.weaken (hX.weaken.app Poly.var)
    ((Poly.pi_zero (PolyEnum.fin hs) (QL.Poly.const (0:ℚ))).weaken) rows.enum_of_fun.weaken

theorem carrierRows_isBasis {s : ℕ} (Y : List (Fin s → ℚ)) :
    QL.IsBasis (carrierRows Y) (Submodule.span ℤ {y | y ∈ Y}) ℤ :=
  isBasis_zgen (Submodule.fg_span (by simpa only [List.coe_toFinset] using Y.toFinset.finite_toSet))

theorem carrierInclusion_spec {s N : ℕ} (Y : List (Fin s → ℚ)) (X : Fin N → Fin s → ℚ)
    (mem : ∀ j, X j ∈ Submodule.span ℤ {y | y ∈ Y}) (z : Fin N → ℤ) :
    latticePoint (carrierRows Y) (carrierInclusion Y X *ᵥ z) = latticePoint X z := by
  have basis := carrierRows_isBasis Y
  let A := carrierInclusion Y X
  have col (j : Fin N) : latticePoint (carrierRows Y) (A.col j) = X j :=
    basis.latticePoint_intSolve (mem j)
  have comb : A *ᵥ z = ∑ j, z j • A.col j := by
    ext k
    simp [mulVec,dotProduct,Matrix.col,Finset.sum_apply,zsmul_eq_mul,mul_comm]
  rw [comb,map_sum,latticePoint_apply X]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul,col]

/-- With the inclusion computed from the two sets of written vectors, exact integer
descent agrees with membership in every term expressed in the reduced carrier basis. -/
theorem carrierInclusion_descent {s N : ℕ} (Y : List (Fin s → ℚ)) (X : Fin N → Fin s → ℚ)
    (mem : ∀ j, X j ∈ Submodule.span ℤ {y | y ∈ Y})
    (W : Submodule ℤ (Fin s → ℚ))
    (rows : List (Fin (finrank ℤ (Submodule.span ℤ {y | y ∈ Y})) → ℤ))
    (rep : ∀ y, y ∈ Submodule.span ℤ {r | r ∈ rows} ↔ latticePoint (carrierRows Y) y ∈ W) (z : Fin N → ℤ) :
    z ∈ Submodule.span ℤ {v | v ∈ descentRows (carrierInclusion Y X) rows} ↔ latticePoint X z ∈ W := by
  rw [descentRows_spec,rep,carrierInclusion_spec Y X mem]

/-- Transport the canonical written basis back to the represented carrier through its injective encoding. -/
theorem carrierRows_basis {s : ℕ} {V : Type} [AddCommGroup V] (X : Submodule ℤ V)
    (f : V →ₗ[ℤ] (Fin s → ℚ)) (inj : Function.Injective f) (Y : List (Fin s → ℚ))
    (span : Submodule.span ℤ {y | y ∈ Y} = X.map f) :
    ∃ b : Basis (Fin (finrank ℤ (Submodule.span ℤ {y | y ∈ Y}))) ℤ X,
      ∀ j, f (b j : V) = carrierRows Y j := by
  let h := carrierRows_isBasis Y
  let c := (Basis.span h.indep).map (LinearEquiv.ofEq _ _ h.spannedLattice_eq)
  let e := (Submodule.equivMapOfInjective f inj X).trans (LinearEquiv.ofEq _ _ span.symm)
  refine ⟨c.map e.symm,fun j => ?_⟩
  have eq := e.apply_symm_apply (c j)
  rw [Basis.map_apply]
  exact (congrArg Subtype.val eq).trans (by
    change ((Basis.span h.indep j : Submodule.span ℤ (Set.range (carrierRows Y))) : Fin s → ℚ) = _
    exact Basis.coe_span_apply h.indep j)

end PrimeFiltration
