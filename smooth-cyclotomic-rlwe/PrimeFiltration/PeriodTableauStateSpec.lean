import PrimeFiltration.PeriodTableauStateData
import PrimeFiltration.PeriodTableauSum

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix Module NumberField

private noncomputable def encodeTableauColumn {E I : Type} [Field E] [NumberField E] {n r : ℕ}
    (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ I) (a : Fin n) :
    Matrix I I E →ₗ[ℚ] (Fin (r*r) → ℚ) where
  toFun B q := θ.equivFun (B (e (finProdFinEquiv.symm q).1) (e (finProdFinEquiv.symm q).2)) a
  map_add' B D := by funext q; simp
  map_smul' c B := by funext q; simp

/-- Decode a written form and put its entries in intrinsic tableau order. -/
noncomputable def decodeTableauForm {E I : Type} [Field E] [NumberField E] {n r : ℕ}
    (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ I) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Matrix I I E :=
  fun i j => θ.equivFun.symm (B (e.symm i) (e.symm j))

private theorem encode_read {E I : Type} [Field E] [NumberField E] {n r : ℕ}
    (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ I) (a : Fin n)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    encodeTableauColumn θ e a (decodeTableauForm θ e B) = tableauCoefficientColumn B a := by
  funext q
  change θ.equivFun (θ.equivFun.symm
    (B (e.symm (e (finProdFinEquiv.symm q).1)) (e.symm (e (finProdFinEquiv.symm q).2)))) a = _
  rw [LinearEquiv.apply_symm_apply, e.symm_apply_apply, e.symm_apply_apply]
  rfl

private theorem projectionRecurrence_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℚ M] [Module ℚ N] (f : M →ₗ[ℚ] N)
    (P : M →ₗ[ℚ] M) (R : N →ₗ[ℚ] N) (commute : ∀ x, f (P x) = R (f x))
    (K : M) (A : ℕ → M) (i : ℕ) :
    Prod.map f f (projectionRecurrence P K A i) =
      projectionRecurrence R (f K) (fun j => f (A j)) i := by
  induction i with
  | zero => simp [projectionRecurrence]
  | succ i ih =>
    have first := congrArg Prod.fst ih
    have second := congrArg Prod.snd ih
    simp only [Prod.map_fst] at first
    simp only [Prod.map_snd] at second
    simp only [projectionRecurrence, Prod.map_apply, commute, map_add, map_sub, map_smul, first, second]

variable {E I J W α : Type} {κ : α → Type} [Field E] [NumberField E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W]
    [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (κ a)]
    {r n : ℕ}

omit [DecidableEq I] [DecidableEq J] [Fintype W] [Fintype α] [LinearOrder α] [OrderBot α] in
private theorem encode_project (C : Calculus E I J W α κ) (θ : Basis (Fin n) ℚ E)
    (e : Fin r ≃ I) (a : Fin n)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) ℚ)
    (proj : C.projMat.submatrix (Prod.map e e) (Prod.map e e) = (P.map (Rat.cast : ℚ → E))ᵀ)
    (B : Matrix I I E) :
    let flat := P.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
    encodeTableauColumn θ e a (C.proj B) = flat.mulVecLin (encodeTableauColumn θ e a B) := by
  let label : Fin (r*r) ≃ I × I := finProdFinEquiv.symm.trans (e.prodCongr e)
  let flat := P.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  funext q
  change θ.equivFun (∑ j, B.uncurry j * C.projMat j (label q)) a =
    ∑ j, flat q j * θ.equivFun (B.uncurry (label j)) a
  rw [← label.sum_comp (fun j => B.uncurry j * C.projMat j (label q)), map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have entry : C.projMat (label j) (label q) = (flat q j : E) :=
    congrFun₂ proj (finProdFinEquiv.symm j) (finProdFinEquiv.symm q)
  rw [entry, mul_comm (B.uncurry _), ← Rat.smul_def, map_smul]
  rfl

set_option maxHeartbeats 1200000 in
/-- The recomputed rational states decode to the actual residual and
weighted covariance of the history in intrinsic tableau coordinates. -/
theorem recomputeTableauState_eq [IsTotallyReal E] (C : Calculus E I J W α κ) (valid : C.Valid)
    (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ I)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) ℚ)
    (proj : C.projMat.submatrix (Prod.map e e) (Prod.map e e) = (P.map (Rat.cast : ℚ → E))ᵀ)
    (K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (history : List (Matrix (Fin r) (Fin r) (Fin n → ℚ))) :
    let out := recomputeTableauState P K history
    let B := decodeTableauForm θ e K
    let A j := decodeTableauForm θ e (history.getD j 0)
    let S := tableauSum C B A history.length
    out.1.map θ.equivFun.symm = S.1.submatrix e e ∧
      out.2.map θ.equivFun.symm = S.2.submatrix e e := by
  let flat := P.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  let B := decodeTableauForm θ e K
  let A j := decodeTableauForm θ e (history.getD j 0)
  let S := tableauSum C B A history.length
  let out := recomputeTableauState P K history
  have col (a : Fin n) : Function.Surjective (encodeTableauColumn θ e a) := by
    intro y
    let Y : Matrix (Fin r) (Fin r) (Fin n → ℚ) := fun i j => Pi.single a (y (finProdFinEquiv (i,j)))
    refine ⟨decodeTableauForm θ e Y, ?_⟩
    rw [encode_read]
    funext q
    change (Pi.single a (y (finProdFinEquiv (finProdFinEquiv.symm q))) : Fin n → ℚ) a = y q
    rw [finProdFinEquiv.apply_symm_apply, Pi.single_eq_same]
  have atColumn (a : Fin n) (X : Matrix I I E) :
      encodeTableauColumn θ e a ((C.proj.restrictScalars ℚ) X) =
      flat.mulVecLin (encodeTableauColumn θ e a X) :=
    encode_project C θ e a P proj X
  have state (a : Fin n) :
      recomputeProjectionState flat (tableauCoefficientColumn K a)
        (history.map fun D => tableauCoefficientColumn D a) =
      Prod.map (encodeTableauColumn θ e a) (encodeTableauColumn θ e a) S := by
    have idem : flat * flat = flat := by
      apply Matrix.ext
      intro i j
      obtain ⟨X, hX⟩ := col a (Pi.single j 1)
      have h := congrArg (fun M => encodeTableauColumn θ e a M i) (valid.proj_proj X)
      change encodeTableauColumn θ e a ((C.proj.restrictScalars ℚ) ((C.proj.restrictScalars ℚ) X)) i =
        encodeTableauColumn θ e a ((C.proj.restrictScalars ℚ) X) i at h
      simp only [atColumn, hX, mulVecLin_apply] at h
      change (flat *ᵥ (flat *ᵥ Pi.single j 1)) i = (flat *ᵥ Pi.single j 1) i at h
      rw [mulVec_mulVec] at h
      simpa only [mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using h
    have hc (j : ℕ) :
        (history.map fun D => tableauCoefficientColumn D a).getD j 0 =
        encodeTableauColumn θ e a (A j) := by
      rw [show A j = decodeTableauForm θ e (history.getD j 0) from rfl, encode_read]
      by_cases hj : j < history.length
      · simp [List.getD_eq_getElem?_getD, hj]
      · simpa only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_none (Nat.le_of_not_gt hj), Option.map_none, Option.getD_none] using
          (show (0 : Fin (r*r) → ℚ) = tableauCoefficientColumn 0 a from rfl)
    rw [recomputeProjectionState_eq flat idem, List.length_map, ← encode_read θ e a K]
    simp only [hc]
    exact (projectionRecurrence_map (encodeTableauColumn θ e a) (C.proj.restrictScalars ℚ)
      flat.mulVecLin (atColumn a) B A history.length).symm
  change out.1.map θ.equivFun.symm = S.1.submatrix e e ∧ out.2.map θ.equivFun.symm = S.2.submatrix e e
  constructor <;> apply Matrix.ext <;> intro x y <;> apply θ.equivFun.injective <;> funext a
  · have eq := congrFun (congrArg Prod.fst (state a)) (finProdFinEquiv (x,y))
    change out.1 x y a = θ.equivFun (S.1
      (e (finProdFinEquiv.symm (finProdFinEquiv (x,y))).1)
      (e (finProdFinEquiv.symm (finProdFinEquiv (x,y))).2)) a at eq
    rw [Equiv.symm_apply_apply] at eq
    change θ.equivFun (θ.equivFun.symm (out.1 x y)) a = θ.equivFun (S.1 (e x) (e y)) a
    rw [LinearEquiv.apply_symm_apply]
    exact eq
  · have eq := congrFun (congrArg Prod.snd (state a)) (finProdFinEquiv (x,y))
    change out.2 x y a = θ.equivFun (S.2
      (e (finProdFinEquiv.symm (finProdFinEquiv (x,y))).1)
      (e (finProdFinEquiv.symm (finProdFinEquiv (x,y))).2)) a at eq
    rw [Equiv.symm_apply_apply] at eq
    change θ.equivFun (θ.equivFun.symm (out.2 x y)) a = θ.equivFun (S.2 (e x) (e y)) a
    rw [LinearEquiv.apply_symm_apply]
    exact eq

end PrimeFiltration.OneField
