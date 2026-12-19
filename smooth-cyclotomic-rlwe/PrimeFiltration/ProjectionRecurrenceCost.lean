import PrimeFiltration.ProjectionRecurrence

namespace PrimeFiltration.OneField
open QL Matrix Finset

private def weightedHistory {m : ℕ} (A : List (Fin m → ℚ)) : Fin m → ℚ :=
  ∑ j : Fin A.length, (1 / (2 : ℚ)^(j.val + 1)) • A.get j

/-- Rebuild both state matrices in rational coordinates from the accepted
covariance history, without applying the projection repeatedly. -/
def recomputeProjectionState {m : ℕ} (P : Matrix (Fin m) (Fin m) ℚ) (K : Fin m → ℚ)
    (A : List (Fin m → ℚ)) : (Fin m → ℚ) × (Fin m → ℚ) :=
  let H := weightedHistory A
  let u := (2 : ℚ)^A.length
  ((u - 1) • (P *ᵥ K) - u • (P *ᵥ H), H)

private theorem weightedHistory_poly {Γ : Ctx} {m : Γ.ι → ℕ} {A : ∀ i, List (Fin (m i) → ℚ)}
    (hm : PolyEnum Γ fun i => Fin (m i)) (hA : Poly Γ A) :
    Poly Γ fun i => weightedHistory (A i) := by
  apply Poly.lam hm
  let Δ := Γ.all fun i => Fin (m i)
  let Δ' := Δ.ext (fun u => Fin (A u.1).length) fun _ j => j ∈ Finset.univ
  have k : Poly Δ' fun v => v.1.2.1 := Poly.var.weaken
  have j : Poly Δ' fun v => v.2.1 := Poly.var
  have exp : PolyU Δ' fun v => v.2.1.val + 1 :=
    (Poly.un_fin_val j hA.un_length.bd.weaken.weaken).un_add (Poly.un_const 1)
  have weight := (Poly.const (1 : ℚ)).rat_div ((Poly.const (2 : ℚ)).rat_pow exp)
  simp only [weightedHistory, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ (PolyEnum.fin hA.un_length).weaken)
    (weight.rat_mul ((hA.weaken.weaken.list_get_apply j).app k))

theorem recomputeProjectionState_poly {Γ : Ctx} {m : Γ.ι → ℕ}
    {P : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ}
    {K : ∀ i, Fin (m i) → ℚ} {A : ∀ i, List (Fin (m i) → ℚ)}
    (hm : PolyEnum Γ fun i => Fin (m i)) (hP : Poly Γ P) (hK : Poly Γ K) (hA : Poly Γ A) :
    Poly Γ fun i => recomputeProjectionState (P i) (K i) (A i) := by
  have hist := weightedHistory_poly hm hA
  have count := (Poly.const (2 : ℚ)).rat_pow hA.un_length
  have pK := Poly.mulVec (Poly.const (1 : ℚ)) hP hK
  have pH := Poly.mulVec (Poly.const (1 : ℚ)) hP hist
  have residual : Poly Γ fun i => (recomputeProjectionState (P i) (K i) (A i)).1 := by
    apply Poly.lam hm
    simp only [recomputeProjectionState, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (((count.rat_sub (Poly.const (1 : ℚ))).weaken).rat_mul (pK.weaken.app Poly.var)).rat_sub
      (count.weaken.rat_mul (pH.weaken.app Poly.var))
  exact residual.mk hist

theorem recomputeProjectionState_eq {m : ℕ} (P : Matrix (Fin m) (Fin m) ℚ)
    (idem : P * P = P) (K : Fin m → ℚ) (A : List (Fin m → ℚ)) :
    recomputeProjectionState P K A =
      projectionRecurrence P.mulVecLin K (fun i => A.getD i 0) A.length := by
  have idempotent (x : Fin m → ℚ) : P.mulVecLin (P.mulVecLin x) = P.mulVecLin x := by
    change P *ᵥ (P *ᵥ x) = P *ᵥ x
    rw [mulVec_mulVec, idem]
  have H := projectionRecurrence_covariance P.mulVecLin K (fun i => A.getD i 0) A.length
  have sumEq : weightedHistory A = ∑ j ∈ Finset.range A.length,
      (1 / (2 : ℚ)^(j+1)) • A.getD j 0 := by
    unfold weightedHistory
    refine Finset.sum_bij (fun j _ => j.val) (fun j _ => Finset.mem_range.mpr j.isLt)
      (fun a _ b _ h => Fin.ext h) (fun j hj => ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩) ?_
    intro j _
    simp [List.getD_eq_getElem?_getD, j.isLt]
  rw [← sumEq] at H
  have W := (projectionRecurrence_invariant P.mulVecLin idempotent K (fun i => A.getD i 0) A.length).2
  rw [H] at W
  exact Prod.ext W.symm H.symm

end PrimeFiltration.OneField
