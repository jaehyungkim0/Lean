import PrimeFiltration.PeriodImprovementEndpoint
import QL.Data.ZModule.Basis

namespace PrimeFiltration.OneField

open QL NumberField Module

/-- The first canonical lattice row, with zero for the empty subgroup. -/
noncomputable def writtenImprovementLineRow {n r : ℕ} (X : Submodule ℤ (Fin r → Fin n → ℚ)) :
    Fin r → Fin n → ℚ :=
  (List.ofFn (zgen X)).headD 0

theorem writtenImprovementLineRow_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {X : ∀ i, Submodule ℤ (Fin (r i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hX : Poly Γ X) :
    Poly Γ fun i => writtenImprovementLineRow (X i) := by
  have zero : Poly Γ fun i => (0 : Fin (r i) → Fin (n i) → ℚ) :=
    Poly.lam (PolyEnum.fin hr) (Poly.lam (PolyEnum.fin hn).weaken (Poly.const 0))
  exact hX.zgen_list.list_headD zero

theorem writtenImprovementLineRow_mem {n r : ℕ} (X : Submodule ℤ (Fin r → Fin n → ℚ))
    (fg : X.FG) (positive : 0 < finrank ℤ X) :
    writtenImprovementLineRow X ∈ X ∧ writtenImprovementLineRow X ≠ 0 := by
  let i : Fin (finrank ℤ X) := ⟨0, positive⟩
  have first : writtenImprovementLineRow X = zgen X i := by
    rw [writtenImprovementLineRow, List.headD_eq_getD, List.getD_eq_getElem _ _ (by simpa using positive)]
    simp [i]
  rw [first]
  exact ⟨(isBasis_zgen fg).mem i, (isBasis_zgen fg).indep.ne_zero i⟩

variable {n r : ℕ} {E J : Type} [Field E] [NumberField E]
    (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ J)

theorem periodReadTableau_injective : Function.Injective (periodReadTableau θ e) := by
  intro x y eq
  funext i
  apply θ.equivFun.symm.injective
  have atRow := congrFun eq (e i)
  change θ.equivFun.symm (x (e.symm (e i))) = θ.equivFun.symm (y (e.symm (e i))) at atRow
  simpa only [e.symm_apply_apply] using atRow

/-- In a decoded integral module, each unit of field rank accounts for
exactly the absolute field degree in the written subgroup rank. -/
theorem periodImprovementRank_eq (X : Submodule ℤ (Fin r → Fin n → ℚ))
    (Y : Submodule (𝓞 E) (J → E)) (decoded : X.map (periodReadTableau θ e) = Y.restrictScalars ℤ) :
    finrank ℤ X = moduleRank Y*n := by
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  calc
    finrank ℤ X = finrank ℤ (X.map (periodReadTableau θ e)) :=
      (Submodule.equivMapOfInjective _ (periodReadTableau_injective θ e) X).finrank_eq
    _ = finrank ℤ Y := by rw [decoded]; rfl
    _ = moduleRank Y*n := (finrank_int_eq_moduleRank_mul (X := Y)).trans (congrArg _ dim)

end PrimeFiltration.OneField
