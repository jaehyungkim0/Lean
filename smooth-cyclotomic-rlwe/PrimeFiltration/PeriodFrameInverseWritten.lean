import PrimeFiltration.PeriodMatrixArithmetic
import PrimeFiltration.PeriodModificationGram

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

/-- Invert a written field frame by solving the systems for its columns. -/
noncomputable def periodFrameInverseWritten {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  Matrix.of fun i j k =>
    periodSolve T B (Function.uncurry (Pi.single j (fun _ : Fin n => (-1 : ℚ)))) (i,k)

theorem periodFrameInverseWritten_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hB : Poly Γ B) :
    Poly Γ fun i => periodFrameInverseWritten (T i) (B i) := by
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam en.weaken.weaken
  let Δ₁ := Γ.all fun i => Fin (r i)
  let Δ₂ := Δ₁.all fun i => Fin (r i.1)
  have j : Poly Δ₂ (fun i => i.2.1) := Poly.var
  have a : Poly Δ₂ (fun i => i.1.2.1) := Poly.var.weaken
  have one : Poly Δ₂ (fun i => fun _ : Fin (n i.1.1) => (-1 : ℚ)) :=
    Poly.lam en.weaken.weaken (Poly.const _)
  have zero : Poly Δ₂ (fun i => fun _ : Fin (n i.1.1) => (0 : ℚ)) :=
    Poly.lam en.weaken.weaken (Poly.const _)
  have column := Poly.pi_single er.weaken.weaken j one zero
  have flat : Poly Δ₂ (fun i => Function.uncurry (Pi.single i.2.1 (fun _ : Fin (n i.1.1) => (-1 : ℚ)))) := by
    apply Poly.lam (er.prod en).weaken.weaken
    exact (column.weaken.app Poly.var.fst).app Poly.var.snd
  exact (periodSolve_poly en.weaken.weaken er.weaken.weaken hT.weaken.weaken hB.weaken.weaken flat).weaken.app
    (a.weaken.mk Poly.var)

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodFrameInverseWritten_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (inj : Function.Injective (B.map θ.equivFun.symm).mulVec) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    (periodFrameInverseWritten T B).map θ.equivFun.symm = (B.map θ.equivFun.symm)⁻¹ := by
  intro T
  let R := B.map θ.equivFun.symm
  have unit : IsUnit R.det := (isUnit_iff_isUnit_det R).1 (mulVec_injective_iff_isUnit.1 inj)
  apply Matrix.ext
  intro i j
  let y : Fin r × Fin n → ℚ := Function.uncurry (Pi.single j (fun _ => (-1 : ℚ)))
  have column : readPeriodVector θ y = Pi.single j (1 : F) := by
    funext a
    rcases eq_or_ne a j with rfl | ne
    · simp only [readPeriodVector, y, Function.uncurry_apply_pair, Pi.single_eq_same]
      exact decode_periodOne hz pres
    · simp [readPeriodVector, y, Pi.single_eq_of_ne ne]
  change readPeriodVector θ (periodSolve T B y) i = R⁻¹ i j
  have solved := periodSolve_eq hz pres size B y unit
  change readPeriodVector θ (periodSolve T B y) = R⁻¹ *ᵥ readPeriodVector θ y at solved
  rw [solved, column]
  simp [mulVec_single]

/-- Express a child form back in the original restriction coordinates. -/
noncomputable def periodWrittenFormUnpull {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B H : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  let I := periodFrameInverseWritten T B
  periodFieldMatMul T Iᵀ (periodFieldMatMul T H I)

theorem periodWrittenFormUnpull_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (B H : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (inj : Function.Injective (B.map θ.equivFun.symm).mulVec) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let I := (B.map θ.equivFun.symm)⁻¹
    (periodWrittenFormUnpull T B H).map θ.equivFun.symm = Iᵀ * (H.map θ.equivFun.symm * I) := by
  intro T I
  unfold periodWrittenFormUnpull
  rw [periodFieldMatMul_decode hz pres size, periodFieldMatMul_decode hz pres size]
  have eq := periodFrameInverseWritten_spec hz pres size B inj
  change (periodFrameInverseWritten T B).map θ.equivFun.symm = I at eq
  change ((periodFrameInverseWritten T B).map θ.equivFun.symm)ᵀ *
    (H.map θ.equivFun.symm * (periodFrameInverseWritten T B).map θ.equivFun.symm) = _
  rw [eq]

theorem periodWrittenFormUnpull_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B H : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hB : Poly Γ B) (hH : Poly Γ H) :
    Poly Γ fun i => periodWrittenFormUnpull (T i) (B i) (H i) := by
  have inv := periodFrameInverseWritten_poly hn hr hT hB
  exact periodFieldMatMul_poly hn hr hT (Poly.transpose (PolyEnum.fin hr) inv (PolyEnum.fin hr)) (periodFieldMatMul_poly hn hr hT hH inv)

end PrimeFiltration.OneField
