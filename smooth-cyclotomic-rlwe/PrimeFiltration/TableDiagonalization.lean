import PrimeFiltration.PrimePowerTowerLine
import PrimeFiltration.PeriodDiagonalization

namespace PrimeFiltration

open QL QL.Descent Module NumberField Matrix OneField

private theorem eliminate_decode {V E : Type} [AddCommGroup V] [Module ℚ V] [DecidableEq V]
    [Field E] [Algebra ℚ E] [DecidableEq E] {r : ℕ}
    (read : V ≃ₗ[ℚ] E) (mul : V → V → V) (inv : V → V)
    (mulOK : ∀ x y, read (mul x y) = read x * read y)
    (invOK : ∀ x, x ≠ 0 → read (inv x) = (read x)⁻¹)
    (B : Matrix (Fin r) (Fin r) V) (order : List (Fin r)) :
    let out := eliminateSymmetric mul inv B order
    (out.1.map read, out.2.map fun t => (read t.1, fun j => read (t.2 j))) =
      eliminateSymmetric (· * ·) Inv.inv (B.map read) order := by
  induction order generalizing B with
  | nil => rfl
  | cons i order ih =>
    have zero : (B.map read) i i = 0 ↔ B i i = 0 := by
      rw [Matrix.map_apply, ← read.map_zero, read.injective.eq_iff]
    by_cases hi : B i i = 0
    · simpa only [eliminateSymmetric, hi, zero, ite_true] using ih B
    · let residual := B - weightedOuter mul (inv (B i i)) (B i)
      have unroll : residual.map read = B.map read -
          weightedOuter (· * ·) (((B.map read) i i)⁻¹) ((B.map read) i) := by
        ext j k
        simp [residual, weightedOuter, mulOK, invOK _ hi]
      simp only [eliminateSymmetric, ite_eq_right hi, ite_eq_right (fun h => hi (zero.1 h))]
      rw [← unroll, ← ih residual]
      simp only [List.map_cons, Matrix.map_apply, invOK _ hi]
      rfl


variable {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

/-- All-place PSD inputs give zero residual and positive pivot weights even
when some leading principal minors vanish. The factors decode over the
original field independently of the field degree. -/
theorem tableDiagonalization_sound (hT : IsMultiplicationTable θ T)
    (inverse : (Fin n → ℚ) → (Fin n → ℚ))
    (invOK : ∀ x, x ≠ 0 → θ.equivFun.symm (inverse x) = (θ.equivFun.symm x)⁻¹)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef) :
    let out := eliminateSymmetric (periodProduct T) inverse B (List.finRange r)
    let ds := out.2.map fun t => (θ.equivFun.symm t.1, fun j => θ.equivFun.symm (t.2 j))
    out.1 = 0 ∧ (ds.map fun t => weightedOuter (· * ·) t.1 t.2).sum = B.map θ.equivFun.symm ∧
      ∀ t ∈ ds, ∀ v : Place F, 0 < v t.1 := by
  classical
  let read := θ.equivFun.symm
  let out := eliminateSymmetric (periodProduct T) inverse B (List.finRange r)
  let ds := out.2.map fun t => (read t.1, fun j => read (t.2 j))
  have sem : (out.1.map read, ds) =
      eliminateSymmetric (· * ·) Inv.inv (B.map read) (List.finRange r) :=
    eliminate_decode read _ _ (decode_periodProduct_of_table hT) invOK _ _
  have spec := fieldDiagonalization v₀ (B.map read) psd
  rw [← sem] at spec
  obtain ⟨residual, sum, pos⟩ := spec
  refine ⟨Matrix.ext (fun i j => read.injective ?_), sum, pos⟩
  change read (out.1 i j) = read (0 : Fin n → ℚ)
  rw [read.map_zero]
  exact congrFun₂ residual i j

/-- The exact real square-root factors of the written diagonalization
have the input covariance at every real place. -/
theorem tableDiagonalization_covariance (hT : IsMultiplicationTable θ T)
    (inverse : (Fin n → ℚ) → (Fin n → ℚ))
    (invOK : ∀ x, x ≠ 0 → θ.equivFun.symm (inverse x) = (θ.equivFun.symm x)⁻¹)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef) (v : Place F) :
    let factors := (eliminateSymmetric (periodProduct T) inverse B (List.finRange r)).2
    (factors.map (fun t => sqf (fun j =>
      √(v (θ.equivFun.symm t.1)) * v (θ.equivFun.symm (t.2 j))))).sum =
      (B.map θ.equivFun.symm).map v := by
  let read := θ.equivFun.symm
  let factors := (eliminateSymmetric (periodProduct T) inverse B (List.finRange r)).2
  let ds := factors.map fun t => (read t.1, fun j => read (t.2 j))
  obtain ⟨_, (sum : (ds.map fun t => weightedOuter (· * ·) t.1 t.2).sum = B.map read),
    (pos : ∀ t ∈ ds, ∀ w : Place F, 0 < w t.1)⟩ := tableDiagonalization_sound hT inverse invOK v₀ B psd
  have split (l : List (F × (Fin r → F))) (positive : ∀ t ∈ l, 0 ≤ v t.1) :
      (l.map fun t => sqf (fun j => √(v t.1) * v (t.2 j))).sum =
        ((l.map fun t => weightedOuter (· * ·) t.1 t.2).sum).map v := by
    induction l with
    | nil => ext i j; simp
    | cons t l ih =>
      have sq : sqf (fun j => √(v t.1) * v (t.2 j)) = (weightedOuter (· * ·) t.1 t.2).map v := by
        ext i j
        have root := Real.sq_sqrt (positive t (by simp))
        simp only [sqf, weightedOuter, Matrix.of_apply, Matrix.map_apply, map_mul, vecMulVec_apply]
        linear_combination (v (t.2 i) * v (t.2 j)) * root
      simp only [List.map_cons, List.sum_cons, Matrix.map_add _ (map_add v), sq]
      rw [ih (fun t ht => positive t (List.mem_cons_of_mem _ ht))]
  have cov := (split ds (fun t ht => (pos t ht v).le)).trans (congrArg (fun M => M.map v) sum)
  dsimp only [ds] at cov
  rw [List.map_map] at cov
  exact cov

end PrimeFiltration
