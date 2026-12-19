import PrimeFiltration.PrimePowerCalculus
import PrimeFiltration.TableWrittenWeyl

namespace PrimeFiltration

open QL QL.P01 QL.Square QL.Shape Matrix Module NumberField OneField

/-- Each entry of a rational matrix has constant period coordinates, with
the sign determined by the period coordinates of one. -/
def writeTableRationalMatrix {n : ℕ} {ι κ : Type}
    (one : Fin n → ℚ) (M : Matrix ι κ ℚ) :
    Matrix ι κ (Fin n → ℚ) := fun a b i => M a b * one i

theorem writeTableRationalMatrix_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {ι κ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (κ i)]
    [∀ i, Enumeration (ι i)] [∀ i, Enumeration (κ i)]
    [∀ i, Enc.Injective (ι i)] [∀ i, Enc.Injective (κ i)]
    {M : ∀ i, Matrix (ι i) (κ i) ℚ} {one : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hOne : Poly Γ one)
    (hi : PolyEnum Γ ι) (hj : PolyEnum Γ κ) (hM : Poly Γ M) :
    Poly Γ fun i => writeTableRationalMatrix (one i) (M i) := by
  apply Poly.lam hi
  apply Poly.lam hj.weaken
  apply Poly.lam (PolyEnum.fin hn).weaken.weaken
  simp only [writeTableRationalMatrix]
  exact ((hM.weaken.weaken.weaken.app Poly.var.weaken.weaken).app Poly.var.weaken).rat_mul
    (hOne.weaken.weaken.weaken.app Poly.var)

variable {n δ g j r u : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

theorem writeTableRationalMatrix_eq {ι κ : Type} {one : Fin n → ℚ}
    (hOne : θ.equivFun.symm one = 1)
    (M : Matrix ι κ ℚ) :
    (writeTableRationalMatrix one M).map θ.equivFun.symm = M.map (Rat.cast : ℚ → F) := by
  apply Matrix.ext
  intro a b
  change θ.equivFun.symm ((M a b) • one) = (M a b : F)
  rw [map_smul, hOne, Rat.smul_def, mul_one]

variable [Part3.Facts] [Part3.Apps] [Pow2Rule]

/-- The upper and lower tableau sets use the order selected by the
written enumeration. The matrix has the column-action orientation. -/
noncomputable def tableCalculusProject (one : Fin n → ℚ) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) :
    Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ) :=
  writeTableRationalMatrix one ((projLowMat hg (2*j)).submatrix
    (Prod.map e e) (Prod.map e e))ᵀ

noncomputable def tableCalculusLift (one : Fin n → ℚ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g)) :
    Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ) :=
  writeTableRationalMatrix one ((ssMap (projSq δ g j)).submatrix e (Prod.map f f))ᵀ

omit [Part3.Facts] in
/-- Decode the written projection to the exact map in the intrinsic
valid calculus. -/
theorem tableCalculusProject_eq {one : Fin n → ℚ}
    (hOne : θ.equivFun.symm one = 1) (U : LatData F (Fin δ))
    (hg : g ∈ Set.Ioo 0 δ) (e : Fin r ≃ SST ((2*j) • ω δ g)) :
    ((tableCalculusProject one hg e).map θ.equivFun.symm)ᵀ =
      (calculus U hg j).projMat.submatrix (Prod.map e e) (Prod.map e e) := by
  rw [tableCalculusProject, writeTableRationalMatrix_eq hOne]
  rfl

omit [Part3.Facts] in
/-- Decode the written lift to the exact tableau lift, after transporting
the argument to intrinsic tableau coordinates. -/
theorem tableCalculusLift_eq {one : Fin n → ℚ}
    (hOne : θ.equivFun.symm one = 1) (U : LatData F (Fin δ))
    (hg : g ∈ Set.Ioo 0 δ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g)) (x : Fin r → F) :
    Matrix.ofPairs ((tableCalculusLift one e f).map θ.equivFun.symm *ᵥ x) =
      ((calculus U hg j).lift₀ (x ∘ e.symm)).submatrix f f := by
  rw [tableCalculusLift, writeTableRationalMatrix_eq hOne]
  apply Matrix.ext
  intro a b
  change (∑ i, ((ssMap (projSq δ g j)) (e i) (f a, f b) : F) * x i) =
    ∑ q, x (e.symm q) * ((ssMap (projSq δ g j)) q (f a, f b) : F)
  rw [← e.sum_comp (fun q => x (e.symm q) * ((ssMap (projSq δ g j)) q (f a, f b) : F))]
  simp only [Equiv.symm_apply_apply, mul_comm]

omit [Part3.Facts] in
/-- Both comparison metrics are computed from the same written Gram. -/
theorem tableCalculusMetrics_eq {one : Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v : Place F) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g)) :
    let C := Square.calculus U hg j
    (tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e).map θ.equivFun.symm =
      C.L.T.submatrix e e ∧
    (tableWrittenWeylMetric T one x.2 (j • ω δ g) f).map θ.equivFun.symm =
      C.L'.T.submatrix f f := by
  have gram := primePowerLatDataMetric_eq x U hx v
  exact ⟨(tableWrittenWeylMetric_eq hT one hOne x.2 _ e).trans (by rw [gram]; rfl),
    (tableWrittenWeylMetric_eq hT one hOne x.2 _ f).trans (by rw [gram]; rfl)⟩

end PrimeFiltration
