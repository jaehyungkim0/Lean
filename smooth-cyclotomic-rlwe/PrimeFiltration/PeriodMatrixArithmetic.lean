import PrimeFiltration.PeriodFieldArithmetic

namespace PrimeFiltration
open QL Module NumberField Matrix Finset

/-- Replace each written field entry by its regular rational matrix. -/
def periodBlockMatrix {n r k : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin k) (Fin n → ℚ)) :
    Matrix (Fin r × Fin n) (Fin k × Fin n) ℚ :=
  of fun a b => periodRegular T (B a.1 b.1) a.2 b.2

theorem periodBlockMatrix_poly {Γ : Ctx} {n r k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (k i)) (Fin (n i) → ℚ)}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hk : PolyEnum Γ fun i => Fin (k i)) (hT : Poly Γ T) (hB : Poly Γ B) :
    Poly Γ fun i => periodBlockMatrix (T i) (B i) := by
  apply Poly.lam (hr.prod hn)
  apply Poly.lam (hk.prod hn).weaken
  simp only [periodBlockMatrix, Matrix.of_apply]
  let Δ := Γ.all fun i => Fin (r i) × Fin (n i)
  let Δ' := Δ.all fun u => Fin (k u.1) × Fin (n u.1)
  have row : Poly Δ (fun u => u.2.1.1) := Poly.var.fst
  have col : Poly Δ' (fun u => u.2.1.1) := Poly.var.fst
  have rowIndex : Poly Δ (fun u => u.2.1.2) := Poly.var.snd
  have colIndex : Poly Δ' (fun u => u.2.1.2) := Poly.var.snd
  have entry := (hB.weaken.weaken.app row.weaken).app col
  exact ((periodRegular_poly hT.weaken.weaken entry).app rowIndex.weaken).app colIndex

/-- Solve a written field linear system by one rational block inversion. -/
noncomputable def periodSolve {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (y : Fin r × Fin n → ℚ) :
    Fin r × Fin n → ℚ := (periodBlockMatrix T B)⁻¹ *ᵥ y

theorem periodSolve_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {y : ∀ i, Fin (r i) × Fin (n i) → ℚ}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hT : Poly Γ T) (hB : Poly Γ B) (hy : Poly Γ y) :
    Poly Γ fun i => periodSolve (T i) (B i) (y i) :=
  Poly.mulVec (Poly.const (1 : ℚ)) (periodBlockMatrix_poly hn hr hr hT hB).matrix_inv hy

/-- Decode a vector of rational coefficient blocks. -/
noncomputable def readPeriodVector {E : Type} [Field E] [NumberField E] {n r : ℕ}
    (θ : Basis (Fin n) ℚ E) (z : Fin r × Fin n → ℚ) : Fin r → E :=
  fun i => θ.equivFun.symm (fun j => z (i,j))

theorem readPeriodVector_injective {E : Type} [Field E] [NumberField E] {n r : ℕ}
    (θ : Basis (Fin n) ℚ E) : Function.Injective (readPeriodVector (r := r) θ) := by
  intro x y eq
  funext j
  obtain ⟨a,b⟩ := j
  exact congrFun (θ.equivFun.symm.injective (congrFun eq a)) b

variable {p n r k : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodBlockMatrix_mulVec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (B : Matrix (Fin r) (Fin k) (Fin n → ℚ)) (y : Fin k × Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    readPeriodVector θ (periodBlockMatrix T B *ᵥ y) =
      B.map θ.equivFun.symm *ᵥ readPeriodVector θ y := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  funext a
  have row : (fun b => (periodBlockMatrix T B *ᵥ y) (a,b)) =
      ∑ j, periodProduct T (B a j) (fun i => y (j,i)) := by
    funext b
    simp only [periodBlockMatrix, Matrix.of_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      periodProduct, Finset.sum_apply]
  change θ.equivFun.symm (fun b => (periodBlockMatrix T B *ᵥ y) (a,b)) = _
  rw [row, map_sum]
  simp only [Matrix.map_apply, mulVec, dotProduct, readPeriodVector]
  exact Finset.sum_congr rfl fun j _ => decode_periodProduct hz pres size (B a j) (fun i => y (j,i))

/-- The rational solve decodes to the actual field solution whenever the
field matrix is invertible. -/
theorem periodSolve_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (y : Fin r × Fin n → ℚ)
    (unit : IsUnit (B.map θ.equivFun.symm).det) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    readPeriodVector θ (periodSolve T B y) =
      (B.map θ.equivFun.symm)⁻¹ *ᵥ readPeriodVector θ y := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let C := periodBlockMatrix T B
  let D := B.map θ.equivFun.symm
  have injD : Function.Injective D.mulVec := mulVec_injective_of_det_ne_zero unit.ne_zero
  have injC : Function.Injective C.mulVec := by
    intro x y equal
    apply readPeriodVector_injective θ
    apply injD
    rw [← periodBlockMatrix_mulVec hz pres size B x, ← periodBlockMatrix_mulVec hz pres size B y]
    exact congrArg (readPeriodVector θ) equal
  have unitC : IsUnit C.det := (isUnit_iff_isUnit_det C).1 (mulVec_injective_iff_isUnit.1 injC)
  change readPeriodVector θ (C⁻¹ *ᵥ y) = D⁻¹ *ᵥ readPeriodVector θ y
  apply injD
  have interpreted := periodBlockMatrix_mulVec hz pres size B (C⁻¹ *ᵥ y)
  change readPeriodVector θ (C *ᵥ (C⁻¹ *ᵥ y)) = D *ᵥ readPeriodVector θ (C⁻¹ *ᵥ y) at interpreted
  rw [mulVec_mulVec, mul_nonsing_inv _ unitC, one_mulVec] at interpreted
  rw [mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
  exact interpreted.symm

end PrimeFiltration
