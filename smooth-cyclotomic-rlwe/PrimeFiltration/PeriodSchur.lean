import PrimeFiltration.PeriodMatrixArithmetic

namespace PrimeFiltration
open QL Module NumberField Matrix

/-- Recompute the full residual from the original written matrix and the
selected principal indices, using a rational block solve. -/
noncomputable def periodSchur {n r k : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (P : Fin k → Fin r) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  let cross := periodBlockMatrix T (B.submatrix id P)
  let solved (j : Fin r) := periodSolve T (B.submatrix P P) (fun a => B (P a.1) j a.2)
  of fun i j => B i j - fun a => (cross *ᵥ solved j) (i,a)

theorem periodSchur_poly {Γ : Ctx} {n r k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {P : ∀ i, Fin (k i) → Fin (r i)}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hk : PolyEnum Γ fun i => Fin (k i)) (hT : Poly Γ T) (hB : Poly Γ B) (hP : Poly Γ P) :
    Poly Γ fun i => periodSchur (T i) (B i) (P i) := by
  have principal : Poly Γ fun i => (B i).submatrix (P i) (P i) := by
    apply Poly.lam hk
    apply Poly.lam hk.weaken
    simp only [Matrix.submatrix_apply]
    poly
  have off : Poly Γ fun i => (B i).submatrix id (P i) := by
    apply Poly.lam hr
    apply Poly.lam hk.weaken
    simp only [Matrix.submatrix_apply, id_eq]
    poly
  let Δ := Γ.all fun i => Fin (r i)
  have target : Poly Δ fun u (a : Fin (k u.1) × Fin (n u.1)) =>
      B u.1 (P u.1 a.1) u.2.1 a.2 := by
    apply Poly.lam (hk.prod hn).weaken
    poly
  have sol := periodSolve_poly hn.weaken hk.weaken hT.weaken principal.weaken target
  have mul := Poly.mulVec (Poly.const (1 : ℚ)) (periodBlockMatrix_poly hn hr hk hT off).weaken sol
  have mulFn : Poly Γ fun i (j : Fin (r i)) =>
      periodBlockMatrix (T i) ((B i).submatrix id (P i)) *ᵥ
        periodSolve (T i) ((B i).submatrix (P i) (P i)) (fun a => B i (P i a.1) j a.2) :=
    Poly.lam hr mul
  unfold periodSchur
  apply Poly.lam hr
  apply Poly.lam hr.weaken
  apply Poly.lam hn.weaken.weaken
  simp only [Matrix.of_apply, Pi.sub_apply]
  poly

variable {p n r k : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- The decoded residual is the Schur expression over the original field.
All rational arithmetic is applied directly to the original written matrix. -/
theorem periodSchur_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (P : Fin k → Fin r)
    (unit : IsUnit ((B.map θ.equivFun.symm).submatrix P P).det) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let D := B.map θ.equivFun.symm
    (periodSchur T B P).map θ.equivFun.symm =
      D - D.submatrix id P * (D.submatrix P P)⁻¹ * D.submatrix P id := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D := B.map θ.equivFun.symm
  let read := θ.equivFun.symm
  apply Matrix.ext
  intro i j
  let y : Fin k × Fin n → ℚ := fun a => B (P a.1) j a.2
  let z := periodSolve T (B.submatrix P P) y
  have solve := periodSolve_eq hz pres size (B.submatrix P P) y unit
  change readPeriodVector θ z = (D.submatrix P P)⁻¹ *ᵥ (D.submatrix P id).col j at solve
  have mul := periodBlockMatrix_mulVec hz pres size (B.submatrix id P) z
  change readPeriodVector θ (periodBlockMatrix T (B.submatrix id P) *ᵥ z) =
    D.submatrix id P *ᵥ readPeriodVector θ z at mul
  rw [solve, mulVec_mulVec, ← Matrix.col_mul_eq_mulVec_col] at mul
  change read (B i j - fun a => (periodBlockMatrix T (B.submatrix id P) *ᵥ z) (i,a)) =
    D i j - (D.submatrix id P * (D.submatrix P P)⁻¹ * D.submatrix P id) i j
  rw [map_sub]
  exact congrArg (D i j - ·) (congrFun mul i)

end PrimeFiltration
