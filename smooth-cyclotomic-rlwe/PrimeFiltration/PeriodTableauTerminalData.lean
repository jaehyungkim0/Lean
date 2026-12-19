import PrimeFiltration.PeriodTableauTerminal
import PrimeFiltration.PeriodTableauStateSpec

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix Module NumberField

/-- Apply the already computed rational low-shape projection to the period
coordinate columns of the written form. -/
def writtenTableauProjection {n r : ℕ}
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  fun i j a => ∑ q : Fin r × Fin r, P (i,j) q * B q.1 q.2 a

theorem writtenTableauProjection_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {P : ∀ i, Matrix (Fin (r i) × Fin (r i)) (Fin (r i) × Fin (r i)) ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hP : Poly Γ P) (hB : Poly Γ B) :
    Poly Γ fun i => writtenTableauProjection (P i) (B i) := by
  let er := PolyEnum.fin hr
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam (PolyEnum.fin hn).weaken.weaken
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ (er.prod er).weaken.weaken.weaken)
  exact ((hP.weaken.weaken.weaken.weaken.app (Poly.var.weaken.weaken.weaken.mk
    Poly.var.weaken.weaken)).app Poly.var).rat_mul
      (((hB.weaken.weaken.weaken.weaken.app Poly.var.fst).app Poly.var.snd).app Poly.var.weaken)

/-- Assemble the written target whose high-shape components will be rounded. -/
def writtenTableauTerminalTarget {n r : ℕ}
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) ℚ) (lam₀ : ℚ)
    (T F Ψ K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (history : List (Matrix (Fin r) (Fin r) (Fin n → ℚ))) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  let H := (recomputeTableauState P K history).2
  H + writtenTableauProjection P (K - H) + (3*lam₀ : ℚ) • T - Ψ - F

variable {E I J W α : Type} {κ : α → Type} [Field E] [NumberField E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W]
    [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (κ a)]
    {r n : ℕ}

omit [DecidableEq I] [DecidableEq J] [Fintype W] [Fintype α] [LinearOrder α] [OrderBot α] in
theorem writtenTableauProjection_eq (C : Calculus E I J W α κ)
    (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ I)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) ℚ)
    (proj : C.projMat.submatrix (Prod.map e e) (Prod.map e e) = (P.map (Rat.cast : ℚ → E))ᵀ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (X : Matrix I I E)
    (decode : B.map θ.equivFun.symm = X.submatrix e e) :
    (writtenTableauProjection P B).map θ.equivFun.symm = (C.proj X).submatrix e e := by
  apply Matrix.ext
  intro i j
  let idx := e.prodCongr e
  have form : (fun a => ∑ q : Fin r × Fin r, P (i,j) q * B q.1 q.2 a) =
      ∑ q : Fin r × Fin r, P (i,j) q • B q.1 q.2 := by
    funext a
    simp
  change θ.equivFun.symm (fun a => ∑ q : Fin r × Fin r, P (i,j) q * B q.1 q.2 a) =
    ∑ q : I × I, X q.1 q.2 * C.projMat q (e i,e j)
  rw [form, map_sum, ← idx.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  have eq : C.projMat (idx q) (e i,e j) = (P (i,j) q : E) := congrFun₂ proj q (i,j)
  rw [map_smul, Rat.smul_def, eq, mul_comm]
  exact congrArg (· * (P (i,j) q : E)) (congrFun₂ decode q.1 q.2)

set_option maxHeartbeats 1200000 in
theorem writtenTableauTerminalTarget_eq [IsTotallyReal E] (C : Calculus E I J W α κ)
    (valid : C.Valid) (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ I)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) ℚ)
    (proj : C.projMat.submatrix (Prod.map e e) (Prod.map e e) = (P.map (Rat.cast : ℚ → E))ᵀ)
    (lam₀ : ℚ) (T F Ψ K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (metric : T.map θ.equivFun.symm = C.L.T.submatrix e e)
    (history : List (Matrix (Fin r) (Fin r) (Fin n → ℚ))) :
    let K₁ := decodeTableauForm θ e K
    let H := (tableauSum C K₁ (fun j => decodeTableauForm θ e (history.getD j 0)) history.length).2
    (writtenTableauTerminalTarget P lam₀ T F Ψ K history).map θ.equivFun.symm =
      (tableauTerminalTarget C lam₀ (decodeTableauForm θ e F) (decodeTableauForm θ e Ψ)
        K₁ H).submatrix e e := by
  let K₁ := decodeTableauForm θ e K
  let H := (tableauSum C K₁ (fun j => decodeTableauForm θ e (history.getD j 0)) history.length).2
  let W := (recomputeTableauState P K history).2
  have hW : W.map θ.equivFun.symm = H.submatrix e e :=
    (recomputeTableauState_eq C valid θ e P proj K history).2
  have hK (M : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
      M.map θ.equivFun.symm = (decodeTableauForm θ e M).submatrix e e := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, submatrix_apply, decodeTableauForm, e.symm_apply_apply]
  have residual : (K - W).map θ.equivFun.symm = (K₁ - H).submatrix e e := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm (K i j - W i j) = K₁ (e i) (e j) - H (e i) (e j)
    rw [map_sub]
    exact congrArg₂ (· - ·) (congrFun₂ (hK K) i j) (congrFun₂ hW i j)
  have hP := writtenTableauProjection_eq C θ e P proj (K - W) (K₁ - H) residual
  apply Matrix.ext
  intro i j
  change θ.equivFun.symm (W i j + writtenTableauProjection P (K - W) i j +
    (3*lam₀ : ℚ) • T i j - Ψ i j - F i j) =
    H (e i) (e j) + (C.proj (K₁-H)) (e i) (e j) + (3*lam₀ : ℚ) • C.L.T (e i) (e j) -
      (decodeTableauForm θ e Ψ) (e i) (e j) - (decodeTableauForm θ e F) (e i) (e j)
  simp only [map_add, map_sub, map_smul]
  rw [show θ.equivFun.symm (W i j) = H (e i) (e j) from congrFun₂ hW i j,
    show θ.equivFun.symm (writtenTableauProjection P (K-W) i j) = C.proj (K₁-H) (e i) (e j)
      from congrFun₂ hP i j,
    show θ.equivFun.symm (T i j) = C.L.T (e i) (e j) from congrFun₂ metric i j]
  rw [map_sub C.proj]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· - ·) rfl (congrFun₂ (hK Ψ) i j)) (congrFun₂ (hK F) i j)

end PrimeFiltration.OneField
