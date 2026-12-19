import PrimeFiltration.PeriodFieldArithmetic
import QL.Lattice.Hermitian.Metric.Real
import PrimeFiltration.PeriodSketch

namespace PrimeFiltration.OneField
open QL QL.Descent NumberField Module Matrix

def weightedOuter {V : Type} {r : ℕ} (mul : V → V → V) (a : V) (u : Fin r → V) :
    Matrix (Fin r) (Fin r) V := of fun i j => mul a (mul (u i) (u j))

/-- Exact symmetric elimination in a fixed order. Zero pivots are skipped.
The residual is returned together with the nonzero pivot factors. -/
def eliminateSymmetric {V : Type} [Zero V] [Sub V] [DecidableEq V] {r : ℕ}
    (mul : V → V → V) (inv : V → V) (B : Matrix (Fin r) (Fin r) V) :
    List (Fin r) → Matrix (Fin r) (Fin r) V × List (V × (Fin r → V))
  | [] => (B, [])
  | i :: tail =>
    if B i i = 0 then eliminateSymmetric mul inv B tail
    else
      let a := inv (B i i)
      let result := eliminateSymmetric mul inv (B - weightedOuter mul a (B i)) tail
      (result.1, (a, B i) :: result.2)

private theorem psd_zero_row {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosSemidef)
    (i : Fin r) (hi : M i i = 0) (j : Fin r) : M i j = 0 := by
  have sq : star (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single i 1) = 0 := by simpa using hi
  have col := congrFun (hM.dotProduct_mulVec_zero_iff.mp sq) j
  simpa [← hM.isHermitian.apply i j] using col

private theorem psd_remainder {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosSemidef)
    (i : Fin r) (hi : M i i ≠ 0) :
    (M - weightedOuter (· * ·) (M i i)⁻¹ (M i)).PosSemidef := by
  let column : Fin r → ℝ := Pi.single i 1
  let row : Fin r → ℝ := (M i i)⁻¹ • M i
  let P := vecMulVec column row
  let D := M - M * P
  have entry (j k : Fin r) : D j k = (M - weightedOuter (· * ·) (M i i)⁻¹ (M i)) j k := by
    simp only [D, P, mul_vecMulVec, column, row, mulVec_single_one, Matrix.sub_apply, vecMulVec_apply,
      col_apply, Pi.smul_apply, smul_eq_mul, weightedOuter, Matrix.of_apply]
    rw [show M j i = M i j by simpa using hM.isHermitian.apply i j]
    ring
  have atPivot (k : Fin r) : D i k = 0 := by
    rw [entry]
    simp only [Matrix.sub_apply, weightedOuter, Matrix.of_apply]
    field_simp
    ring
  have orthogonal : Pᴴ * D = 0 := by
    have hP : Pᴴ = vecMulVec row column := by
      ext j k
      simp [P, vecMulVec_apply, mul_comm]
    ext j k
    rw [hP, vecMulVec_mul]
    simp [vecMulVec_apply, column, atPivot]
  have projection : (1 - P)ᴴ * M * (1 - P) = D := by
    rw [Matrix.mul_assoc, mul_sub, mul_one]
    change (1 - P)ᴴ * D = D
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, one_mul, orthogonal, sub_zero]
  rw [← Matrix.ext entry, ← projection]
  exact hM.conjTranspose_mul_mul_same (1 - P)

private theorem fieldEliminate_spec {E : Type} [Field E] [DecidableEq E] {r : ℕ}
    (v₀ : Place E) (B : Matrix (Fin r) (Fin r) E) (order : List (Fin r))
    (psd : ∀ v : Place E, (B.map v).PosSemidef) (done : ∀ i, i ∉ order → B i i = 0) :
    let result := eliminateSymmetric (· * ·) Inv.inv B order
    result.1 = 0 ∧ (result.2.map fun t => weightedOuter (· * ·) t.1 t.2).sum = B ∧
      ∀ t ∈ result.2, ∀ v : Place E, 0 < v t.1 := by
  induction order generalizing B with
  | nil =>
    have zero : B = 0 := by
      ext i j
      apply v₀.injective
      change (B.map v₀) i j = v₀ (0 : E)
      rw [map_zero]
      exact psd_zero_row (psd v₀) i (by simp [done i (by simp)]) j
    simp [eliminateSymmetric, zero]
  | cons i order ih =>
    by_cases hi : B i i = 0
    · simp only [eliminateSymmetric, hi]
      exact ih B psd (fun j hj => by
        by_cases e : j = i
        · simpa [e] using hi
        · exact done j (by simp [e, hj]))
    · let a := (B i i)⁻¹
      let N := B - weightedOuter (· * ·) a (B i)
      have nv (v : Place E) : (B.map v) i i ≠ 0 := (map_ne_zero v).2 hi
      have pos (v : Place E) : 0 < (B.map v) i i := (psd v).diag_nonneg.lt_of_ne (nv v).symm
      have Npos (v : Place E) : (N.map v).PosSemidef := by
        have eq : N.map v = B.map v - weightedOuter (· * ·) ((B.map v) i i)⁻¹ ((B.map v) i) := by
          ext j k
          simp [N, a, weightedOuter]
        rw [eq]
        exact psd_remainder (psd v) i (nv v)
      have zeros (j : Fin r) (hj : j ∉ order) : N j j = 0 := by
        by_cases e : j = i
        · subst j
          simp only [N, a, Matrix.sub_apply, weightedOuter, Matrix.of_apply]
          field_simp
          ring
        · have diag := done j (by simp [e, hj])
          have vanish : B i j = 0 := by
            apply v₀.injective
            have col := psd_zero_row (psd v₀) j (by simp [diag]) i
            have sym : (B.map v₀) i j = (B.map v₀) j i := by
              simpa using (psd v₀).isHermitian.apply j i
            change (B.map v₀) i j = v₀ (0 : E)
            rw [map_zero]
            exact sym.trans col
          simp [N, weightedOuter, diag, vanish]
      obtain ⟨hzero, hsum, hpos⟩ := ih N Npos zeros
      simp only [eliminateSymmetric, ite_eq_right hi]
      change (eliminateSymmetric (· * ·) Inv.inv N order).1 = 0 ∧
        weightedOuter (· * ·) a (B i) +
          ((eliminateSymmetric (· * ·) Inv.inv N order).2.map
            fun t => weightedOuter (· * ·) t.1 t.2).sum = B ∧ _
      refine ⟨hzero, ?_, ?_⟩
      · rw [hsum]
        dsimp only [N]
        abel
      · intro t ht v
        rcases List.mem_cons.mp ht with eq | tail
        · subst t
          simpa [a] using inv_pos.mpr (pos v)
        · exact hpos t tail v

/-- In a field with a real place, exact symmetric elimination gives a
placewise positive sum of weighted rank-one matrices. -/
theorem fieldDiagonalization {E : Type} [Field E] [DecidableEq E] {r : ℕ}
    (v₀ : Place E) (B : Matrix (Fin r) (Fin r) E) (psd : ∀ v : Place E, (B.map v).PosSemidef) :
    let result := eliminateSymmetric (· * ·) Inv.inv B (List.finRange r)
    result.1 = 0 ∧ (result.2.map fun t => weightedOuter (· * ·) t.1 t.2).sum = B ∧
      ∀ t ∈ result.2, ∀ v : Place E, 0 < v t.1 :=
  fieldEliminate_spec v₀ B (List.finRange r) psd (by simp)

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

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- The factors are extracted using only the written period coefficients and
the multiplication table. -/
noncomputable def writtenDiagonalization {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) × List ((Fin n → ℚ) × (Fin r → Fin n → ℚ)) :=
  eliminateSymmetric (periodProduct T) (periodInverse T) B (List.finRange r)

/-- All-place PSD inputs give zero residual and positive pivot weights even
when some leading principal minors vanish. The factors decode over the
original field independently of the field degree. -/
theorem writtenDiagonalization_sound (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let out := writtenDiagonalization T B
    let ds := out.2.map fun t => (θ.equivFun.symm t.1, fun j => θ.equivFun.symm (t.2 j))
    out.1 = 0 ∧ (ds.map fun t => weightedOuter (· * ·) t.1 t.2).sum = B.map θ.equivFun.symm ∧
      ∀ t ∈ ds, ∀ v : Place F, 0 < v t.1 := by
  classical
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let read := θ.equivFun.symm
  let out := writtenDiagonalization T B
  let ds := out.2.map fun t => (read t.1, fun j => read (t.2 j))
  have sem : (out.1.map read, ds) =
      eliminateSymmetric (· * ·) Inv.inv (B.map read) (List.finRange r) :=
    eliminate_decode read _ _ (decode_periodProduct hz pres size) (decode_periodInverse hz pres size) _ _
  have spec := fieldDiagonalization v₀ (B.map read) psd
  rw [← sem] at spec
  obtain ⟨residual, sum, pos⟩ := spec
  refine ⟨Matrix.ext (fun i j => read.injective ?_), sum, pos⟩
  change read (out.1 i j) = read (0 : Fin n → ℚ)
  rw [read.map_zero]
  exact congrFun₂ residual i j

/-- The exact real square-root factors of the written diagonalization
have the input covariance at every real place. -/
theorem writtenDiagonalization_covariance (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef) (v : Place F) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let factors := (writtenDiagonalization T B).2
    (factors.map (fun t => sqf (fun j =>
      √(v (θ.equivFun.symm t.1)) * v (θ.equivFun.symm (t.2 j))))).sum =
      (B.map θ.equivFun.symm).map v := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let read := θ.equivFun.symm
  let factors := (writtenDiagonalization T B).2
  let ds := factors.map fun t => (read t.1, fun j => read (t.2 j))
  obtain ⟨_, (sum : (ds.map fun t => weightedOuter (· * ·) t.1 t.2).sum = B.map read),
    (pos : ∀ t ∈ ds, ∀ w : Place F, 0 < w t.1)⟩ := writtenDiagonalization_sound hz pres size v₀ B psd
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

end PrimeFiltration.OneField
