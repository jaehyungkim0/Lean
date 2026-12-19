import PrimeFiltration.PrimePowerModificationChain
import PrimeFiltration.PeriodFrameInverseWritten

namespace PrimeFiltration

open QL Matrix Module NumberField OneField

theorem primePowerSolve_eq {n r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (y : Fin r × Fin n → ℚ)
    (unit : IsUnit (B.map θ.equivFun.symm).det) :
    readPeriodVector θ (periodSolve T B y) =
      (B.map θ.equivFun.symm)⁻¹ *ᵥ readPeriodVector θ y := by
  let C := periodBlockMatrix T B
  let D := B.map θ.equivFun.symm
  have injD : Function.Injective D.mulVec := mulVec_injective_of_det_ne_zero unit.ne_zero
  have injC : Function.Injective C.mulVec := by
    intro x y equal
    apply readPeriodVector_injective θ
    apply injD
    rw [← periodBlockMatrix_mulVec_of_table hT B x, ← periodBlockMatrix_mulVec_of_table hT B y]
    exact congrArg (readPeriodVector θ) equal
  have unitC : IsUnit C.det := (isUnit_iff_isUnit_det C).1 (mulVec_injective_iff_isUnit.1 injC)
  change readPeriodVector θ (C⁻¹ *ᵥ y) = D⁻¹ *ᵥ readPeriodVector θ y
  apply injD
  have interpreted := periodBlockMatrix_mulVec_of_table hT B (C⁻¹ *ᵥ y)
  change readPeriodVector θ (C *ᵥ (C⁻¹ *ᵥ y)) = D *ᵥ readPeriodVector θ (C⁻¹ *ᵥ y) at interpreted
  rw [mulVec_mulVec, mul_nonsing_inv _ unitC, one_mulVec] at interpreted
  rw [mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
  exact interpreted.symm


/-- Invert the written frame using the unit row of the actual basis. -/
noncomputable def primePowerFrameInverse {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  Matrix.of fun i j k =>
    periodSolve T B (Function.uncurry (Pi.single j (fun k : Fin n => (primePowerUnitRow T k : ℚ)))) (i,k)

theorem primePowerFrameInverse_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hB : Poly Γ B) :
    Poly Γ fun i => primePowerFrameInverse (T i) (B i) := by
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam en.weaken.weaken
  let Δ₁ := Γ.all fun i => Fin (r i)
  let Δ₂ := Δ₁.all fun i => Fin (r i.1)
  have j : Poly Δ₂ (fun i => i.2.1) := Poly.var
  have a : Poly Δ₂ (fun i => i.1.2.1) := Poly.var.weaken
  have one : Poly Δ₂ (fun i => fun k : Fin (n i.1.1) => (primePowerUnitRow (T i.1.1) k : ℚ)) :=
    Poly.lam en.weaken.weaken (((primePowerUnitRow_poly hn hT).weaken.weaken.weaken.app Poly.var).rat_intCast)
  have zero : Poly Δ₂ (fun i => fun _ : Fin (n i.1.1) => (0 : ℚ)) :=
    Poly.lam en.weaken.weaken (Poly.const _)
  have column := Poly.pi_single er.weaken.weaken j one zero
  have flat : Poly Δ₂ (fun i => Function.uncurry (Pi.single i.2.1 (fun k : Fin (n i.1.1) => (primePowerUnitRow (T i.1.1) k : ℚ)))) := by
    apply Poly.lam (er.prod en).weaken.weaken
    exact (column.weaken.app Poly.var.fst).app Poly.var.snd
  exact (periodSolve_poly en.weaken.weaken er.weaken.weaken hT.weaken.weaken hB.weaken.weaken flat).weaken.app
    (a.weaken.mk Poly.var)

theorem primePowerFrameInverse_spec {n r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (inj : Function.Injective (B.map θ.equivFun.symm).mulVec) :
    (primePowerFrameInverse T B).map θ.equivFun.symm = (B.map θ.equivFun.symm)⁻¹ := by
  let R := B.map θ.equivFun.symm
  have unit : IsUnit R.det := (isUnit_iff_isUnit_det R).1 (mulVec_injective_iff_isUnit.1 inj)
  apply Matrix.ext
  intro i j
  let y : Fin r × Fin n → ℚ := Function.uncurry (Pi.single j (fun k => (primePowerUnitRow T k : ℚ)))
  have column : readPeriodVector θ y = Pi.single j (1 : F) := by
    funext a
    rcases eq_or_ne a j with rfl | ne
    · simp only [readPeriodVector, y, Function.uncurry_apply_pair, Pi.single_eq_same]
      exact hOne
    · simp [readPeriodVector, y, Pi.single_eq_of_ne ne]
  change readPeriodVector θ (periodSolve T B y) i = R⁻¹ i j
  have solved := primePowerSolve_eq hT B y unit
  change readPeriodVector θ (periodSolve T B y) = R⁻¹ *ᵥ readPeriodVector θ y at solved
  rw [solved, column]
  simp [mulVec_single]


noncomputable def primePowerWrittenFormUnpull {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B H : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  let I := primePowerFrameInverse T B
  periodFieldMatMul T Iᵀ (periodFieldMatMul T H I)

theorem primePowerWrittenFormUnpull_spec {n r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B H : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (inj : Function.Injective (B.map θ.equivFun.symm).mulVec) :
    let I := (B.map θ.equivFun.symm)⁻¹
    (primePowerWrittenFormUnpull T B H).map θ.equivFun.symm = Iᵀ * (H.map θ.equivFun.symm * I) := by
  intro I
  unfold primePowerWrittenFormUnpull
  rw [periodFieldMatMul_decode_of_table hT, periodFieldMatMul_decode_of_table hT, Matrix.transpose_map,
    primePowerFrameInverse_spec hT hOne B inj]

theorem primePowerWrittenFormUnpull_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B H : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hB : Poly Γ B) (hH : Poly Γ H) :
    Poly Γ fun i => primePowerWrittenFormUnpull (T i) (B i) (H i) := by
  have inv := primePowerFrameInverse_poly hn hr hT hB
  exact periodFieldMatMul_poly hn hr hT (Poly.transpose (PolyEnum.fin hr) inv (PolyEnum.fin hr))
    (periodFieldMatMul_poly hn hr hT hH inv)

end PrimeFiltration
