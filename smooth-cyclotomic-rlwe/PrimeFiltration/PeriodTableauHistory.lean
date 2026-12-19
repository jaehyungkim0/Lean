import PrimeFiltration.PeriodTableauStateSpec

namespace PrimeFiltration.OneField
open QL QL.Shape QL.Square QL.Descent Matrix Module NumberField

def nextTableauCovariance {n r : ℕ}
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) ℚ)
    (K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (history : List (Matrix (Fin r) (Fin r) (Fin n → ℚ))) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  K + (2 : ℚ) • (recomputeTableauState P K history).1

theorem nextTableauCovariance_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {P : ∀ i, Matrix (Fin (r i) × Fin (r i)) (Fin (r i) × Fin (r i)) ℚ}
    {K : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {history : ∀ i, List (Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ))}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyU Γ r)
    (hP : Poly Γ P) (hK : Poly Γ K) (hHistory : Poly Γ history) :
    Poly Γ fun i => nextTableauCovariance (P i) (K i) (history i) := by
  have state := (recomputeTableauState_poly hn hr hP hK hHistory).fst
  let er := PolyEnum.fin hr
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam hn.weaken.weaken
  let Ω := ((Γ.all fun i => Fin (r i)).all fun u => Fin (r u.1)).all fun u => Fin (n u.1.1)
  have i : Poly Ω fun q => q.1.1.2.1 := Poly.var.weaken.weaken
  have j : Poly Ω fun q => q.1.2.1 := Poly.var.weaken
  have a : Poly Ω fun q => q.2.1 := Poly.var
  exact (((hK.weaken.weaken.weaken.app i).app j).app a).rat_add
    ((Poly.const (2 : ℚ)).rat_mul (((state.weaken.weaken.weaken.app i).app j).app a))

variable {E I J W α : Type} {κ : α → Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W]
    [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (κ a)]
    {r n : ℕ} (C : Calculus E I J W α κ)
    (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ I)

theorem nextTableauCovariance_eq (valid : C.Valid)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) ℚ)
    (proj : C.projMat.submatrix (Prod.map e e) (Prod.map e e) = (P.map (Rat.cast : ℚ → E))ᵀ)
    (K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (history : List (Matrix (Fin r) (Fin r) (Fin n → ℚ))) :
    let K₀ := decodeTableauForm θ e K
    let A j := decodeTableauForm θ e (history.getD j 0)
    (nextTableauCovariance P K history).map θ.equivFun.symm =
      (tableauToSketch C K₀ A history.length).submatrix e e := by
  have state := (recomputeTableauState_eq C valid θ e P proj K history).1
  apply Matrix.ext
  intro i j
  have entry := congrFun₂ state i j
  change θ.equivFun.symm (K i j + (2 : ℚ) • (recomputeTableauState P K history).1 i j) =
    decodeTableauForm θ e K (e i) (e j) + (2 : ℚ) • _
  simp only [decodeTableauForm, Equiv.symm_apply_apply, map_add, map_smul]
  simp only [Matrix.map_apply, Matrix.submatrix_apply] at entry
  exact congrArg (fun z : E => θ.equivFun.symm (K i j) + (2 : ℚ) • z) entry

private theorem projectionRecurrence_congr_prefix {M : Type} [AddCommGroup M] [Module ℚ M]
    (P : M →ₗ[ℚ] M) (K : M) {A A' : ℕ → M} {i : ℕ}
    (same : ∀ j < i, A j = A' j) :
    projectionRecurrence P K A i = projectionRecurrence P K A' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have before := ih fun j hj => same j (by omega)
    simp only [projectionRecurrence, before, same i (Nat.lt_succ_self _)]

omit [IsTotallyReal E] in
/-- Appending an accepted covariance preserves the iteration invariants
of the decoded written history. -/
theorem tableauHistory_append (valid : C.Valid)
    {s : ℕ} {b : ℚ} (hb : 0 ≤ b)
    (K : Matrix I I E)
    (history : List (Matrix (Fin r) (Fin r) (Fin n → ℚ)))
    (D : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (inv : TableauSumInv C s b K
      (fun j => decodeTableauForm θ e (history.getD j 0)) history.length)
    {z : Fin s → I → E}
    (written : D.map θ.equivFun.symm = (tableauCovariance z).submatrix e e)
    (accepted : IsTableauSketch C b (tableauToSketch C K
      (fun j => decodeTableauForm θ e (history.getD j 0)) history.length) z) :
    TableauSumInv C s b K
      (fun j => decodeTableauForm θ e ((history ++ [D]).getD j 0)) (history ++ [D]).length := by
  let A j := decodeTableauForm θ e (history.getD j 0)
  let A' j := decodeTableauForm θ e ((history ++ [D]).getD j 0)
  have same (j : ℕ) (hj : j < history.length) : A j = A' j := by
    simp only [A, A', List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  have prev : tableauSum C K A history.length = tableauSum C K A' history.length :=
    projectionRecurrence_congr_prefix _ _ same
  have covariance : A' history.length = tableauCovariance z := by
    apply Matrix.ext
    intro i j
    have h := congrFun₂ written (e.symm i) (e.symm j)
    simpa only [A', decodeTableauForm, List.getD_eq_getElem?_getD,
      List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
      Matrix.submatrix_apply, Matrix.map_apply, Equiv.apply_symm_apply] using h
  have inv' : TableauSumInv C s b K A' history.length := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← prev]; exact inv.residual_symm
    · rw [← prev]; exact inv.residual_le
    · rw [← prev]; exact inv.covariance_nonneg
    · rw [← prev]; exact inv.covariance_rank
    · rw [← prev]; exact inv.covariance_sup
  have accepted' : IsTableauSketch C b (tableauToSketch C K A' history.length) z := by
    unfold tableauToSketch at accepted ⊢
    rwa [← prev]
  simpa only [List.length_append, List.length_singleton] using inv'.step C valid hb covariance accepted'

end PrimeFiltration.OneField
