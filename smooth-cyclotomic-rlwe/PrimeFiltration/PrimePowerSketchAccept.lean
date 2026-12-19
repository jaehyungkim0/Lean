import PrimeFiltration.PeriodSketchProgram

namespace PrimeFiltration

open QL QL.Descent NumberField Module Matrix Finset OneField

theorem primePowerAbsLe_of_table {n r : ℕ} {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    periodAbsLe T B cap ↔ AbsLe (B.map θ.equivFun.symm) (cap.map θ.equivFun.symm) := by
  unfold periodAbsLe AbsLe TotLe
  have check (x : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
      (periodTraceGram T x).PosSemidef ↔ ∀ v : Place F, ((x.map θ.equivFun.symm).map v).PosSemidef :=
    periodTraceGram_psd_of_table hT x
  rw [check (cap - B), check (cap + B)]
  have minus (v : Place F) :
      ((cap - B).map θ.equivFun.symm).map v =
        (cap.map θ.equivFun.symm).map v - (B.map θ.equivFun.symm).map v := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
  have plus (v : Place F) :
      ((cap + B).map θ.equivFun.symm).map v =
        (cap.map θ.equivFun.symm).map v - (-(B.map θ.equivFun.symm)).map v := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, map_add,
      map_neg, sub_neg_eq_add]
  simp only [minus, plus, Matrix.le_iff]

private def primePowerLinearApply {n : ℕ} {I J : Type} [Fintype J]
    (T : Fin n → Fin n → Fin n → ℚ)
    (P : Matrix I J (Fin n → ℚ)) (x : J → Fin n → ℚ) : I → Fin n → ℚ :=
  fun i a => ∑ j, periodProduct T (P i j) (x j) a

variable {n r u : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

omit [IsTotallyReal F] in
/-- The written covariance decodes to the actual field covariance. -/
theorem periodMeanSq_eq_of_table {s : ℕ} (hT : IsMultiplicationTable θ T) (rows : Fin s → Fin r → Fin n → ℚ) :
    (periodMeanSq T rows).map θ.equivFun.symm =
      (s : F)⁻¹ • ∑ l, sqf (fun j => θ.equivFun.symm (rows l j)) := by
  apply Matrix.ext
  intro j k
  change θ.equivFun.symm (periodMeanSq T rows j k) = _
  have eq : periodMeanSq T rows j k = (s : ℚ)⁻¹ •
      ∑ l, periodProduct T (rows l j) (rows l k) := by
    funext a
    simp [periodMeanSq, Pi.smul_apply]
  rw [eq, map_smul, map_sum]
  simp only [Algebra.smul_def, map_inv₀, map_natCast, Matrix.smul_apply,
    Matrix.sum_apply, sqf, vecMulVec_apply]
  congr 1
  exact Finset.sum_congr rfl fun l _ => decode_periodProduct_of_table hT (rows l j) (rows l k)

omit [IsTotallyReal F] in
private theorem primePowerLinearApply_eq {I J : Type} [Fintype J]
    (hT : IsMultiplicationTable θ T)
    (P : Matrix I J (Fin n → ℚ)) (x : J → Fin n → ℚ) (i : I) :
    θ.equivFun.symm (primePowerLinearApply T P x i) =
      (P.map θ.equivFun.symm *ᵥ fun j => θ.equivFun.symm (x j)) i := by
  have eq : primePowerLinearApply T P x i = ∑ j, periodProduct T (P i j) (x j) := by
    funext a
    simp only [primePowerLinearApply, Finset.sum_apply]
  change θ.equivFun.symm (primePowerLinearApply T P x i) = _
  rw [eq, map_sum]
  exact Finset.sum_congr rfl fun j _ => decode_periodProduct_of_table hT (P i j) (x j)

/-- The written checks are equivalent to the field order tests for the
represented projection and lift. The projection is represented in the
same orientation as the row-vector action in `Calculus.proj`. -/
theorem primePowerSketchAccept_iff {s : ℕ} (hT : IsMultiplicationTable θ T)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (liftCap : Matrix (Fin u) (Fin u) (Fin n → ℚ)) (rows : Fin s → Fin r → Fin n → ℚ) :
    let read := θ.equivFun.symm
    let R := B.map read - (s : F)⁻¹ • ∑ l, sqf (fun j => read (rows l j))
    periodSketchAccept T P L B cap liftCap rows ↔
      AbsLe (Matrix.ofPairs (R.uncurry ᵥ* (P.map read)ᵀ)) (cap.map read) ∧
      ∀ l, AbsLe (Matrix.ofPairs (L.map read *ᵥ fun j => read (rows l j))) (liftCap.map read) := by
  let read := θ.equivFun.symm
  let residual := B - periodMeanSq T rows
  let R := B.map read - (s : F)⁻¹ • ∑ l, sqf (fun j => read (rows l j))
  have res : residual.map read = R := by
    have mapSub : residual.map read = B.map read - (periodMeanSq T rows).map read := by
      apply Matrix.ext
      intro i j
      simp only [residual, Matrix.map_apply, Matrix.sub_apply, map_sub]
    rw [mapSub, (show (periodMeanSq T rows).map read = _ from periodMeanSq_eq_of_table hT rows)]
  have first : (Matrix.ofPairs (primePowerLinearApply T P residual.uncurry)).map read =
      Matrix.ofPairs (R.uncurry ᵥ* (P.map read)ᵀ) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Matrix.ofPairs_apply, Matrix.ofPairs_apply]
    rw [primePowerLinearApply_eq hT]
    change ∑ k, read (P (i,j) k) * read (residual k.1 k.2) = _
    apply Finset.sum_congr rfl
    intro k _
    rw [show read (residual k.1 k.2) = R k.1 k.2 from congrFun₂ res k.1 k.2, mul_comm]
    rfl
  have second (l : Fin s) : (Matrix.ofPairs (primePowerLinearApply T L (rows l))).map read =
      Matrix.ofPairs (L.map read *ᵥ fun j => read (rows l j)) := by
    exact Matrix.ext fun i j => primePowerLinearApply_eq hT L (rows l) (i,j)
  change periodAbsLe T (Matrix.ofPairs (primePowerLinearApply T P residual.uncurry)) cap ∧
    (∀ l, periodAbsLe T (Matrix.ofPairs (primePowerLinearApply T L (rows l))) liftCap) ↔ _
  apply and_congr
  · exact (primePowerAbsLe_of_table hT _ _).trans (by rw [first])
  · apply forall_congr'
    intro l
    exact (primePowerAbsLe_of_table hT _ _).trans (by rw [second])

end PrimeFiltration
