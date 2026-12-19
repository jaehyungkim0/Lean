import PrimeFiltration.PrimePowerWrittenWeyl
import PrimeFiltration.PeriodCalculusMetric

namespace PrimeFiltration

open QL QL.P01 QL.Square QL.Shape Matrix Module NumberField OneField

/-- Each entry of a rational matrix has constant period coordinates, with
the sign determined by the period coordinates of one. -/
def writePrimePowerRationalMatrix {n : ℕ} {ι κ : Type}
    (T : Fin n → Fin n → Fin n → ℚ) (M : Matrix ι κ ℚ) :
    Matrix ι κ (Fin n → ℚ) := fun a b i => M a b * primePowerUnitRow T i

theorem writePrimePowerRationalMatrix_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {ι κ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (κ i)]
    [∀ i, Enumeration (ι i)] [∀ i, Enumeration (κ i)]
    [∀ i, Enc.Injective (ι i)] [∀ i, Enc.Injective (κ i)]
    {M : ∀ i, Matrix (ι i) (κ i) ℚ} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T)
    (hi : PolyEnum Γ ι) (hj : PolyEnum Γ κ) (hM : Poly Γ M) :
    Poly Γ fun i => writePrimePowerRationalMatrix (T i) (M i) := by
  apply Poly.lam hi
  apply Poly.lam hj.weaken
  apply Poly.lam (PolyEnum.fin hn).weaken.weaken
  simp only [writePrimePowerRationalMatrix]
  exact ((hM.weaken.weaken.weaken.app Poly.var.weaken.weaken).app Poly.var.weaken).rat_mul
    (((primePowerUnitRow_poly hn hT).weaken.weaken.weaken.app Poly.var).rat_intCast)

variable {n δ g j r u : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

theorem writePrimePowerRationalMatrix_eq {ι κ : Type}
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (M : Matrix ι κ ℚ) :
    (writePrimePowerRationalMatrix T M).map θ.equivFun.symm = M.map (Rat.cast : ℚ → F) := by
  apply Matrix.ext
  intro a b
  change θ.equivFun.symm ((M a b) • fun i => (primePowerUnitRow T i : ℚ)) = (M a b : F)
  rw [map_smul, hOne, Rat.smul_def, mul_one]

variable [Part3.Facts] [Part3.Apps] [Pow2Rule]

/-- The upper and lower tableau sets use the order selected by the
written enumeration. The matrix has the column-action orientation. -/
noncomputable def primePowerCalculusProject (T : Fin n → Fin n → Fin n → ℚ) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) :
    Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ) :=
  writePrimePowerRationalMatrix T ((projLowMat hg (2*j)).submatrix
    (Prod.map e e) (Prod.map e e))ᵀ

noncomputable def primePowerCalculusLift (T : Fin n → Fin n → Fin n → ℚ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g)) :
    Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ) :=
  writePrimePowerRationalMatrix T ((ssMap (projSq δ g j)).submatrix e (Prod.map f f))ᵀ

omit [Part3.Facts] in
/-- Decode the written projection to the exact map in the intrinsic
valid calculus. -/
theorem primePowerCalculusProject_eq 
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1) (U : LatData F (Fin δ))
    (hg : g ∈ Set.Ioo 0 δ) (e : Fin r ≃ SST ((2*j) • ω δ g)) :
    ((primePowerCalculusProject T hg e).map θ.equivFun.symm)ᵀ =
      (calculus U hg j).projMat.submatrix (Prod.map e e) (Prod.map e e) := by
  rw [primePowerCalculusProject, writePrimePowerRationalMatrix_eq hOne]
  rfl

omit [Part3.Facts] in
/-- Decode the written lift to the exact tableau lift, after transporting
the argument to intrinsic tableau coordinates. -/
theorem primePowerCalculusLift_eq 
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1) (U : LatData F (Fin δ))
    (hg : g ∈ Set.Ioo 0 δ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g)) (x : Fin r → F) :
    Matrix.ofPairs ((primePowerCalculusLift T e f).map θ.equivFun.symm *ᵥ x) =
      ((calculus U hg j).lift₀ (x ∘ e.symm)).submatrix f f := by
  rw [primePowerCalculusLift, writePrimePowerRationalMatrix_eq hOne]
  apply Matrix.ext
  intro a b
  change (∑ i, ((ssMap (projSq δ g j)) (e i) (f a, f b) : F) * x i) =
    ∑ q, x (e.symm q) * ((ssMap (projSq δ g j)) q (f a, f b) : F)
  rw [← e.sum_comp (fun q => x (e.symm q) * ((ssMap (projSq δ g j)) q (f a, f b) : F))]
  simp only [Equiv.symm_apply_apply, mul_comm]

omit [Part3.Facts] in
/-- Both comparison metrics are computed from the same written Gram. -/
theorem primePowerCalculusMetrics_eq
    (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v : Place F) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g)) :
    let C := Square.calculus U hg j
    (primePowerWrittenWeylMetric T x.2 ((2*j) • ω δ g) e).map θ.equivFun.symm =
      C.L.T.submatrix e e ∧
    (primePowerWrittenWeylMetric T x.2 (j • ω δ g) f).map θ.equivFun.symm =
      C.L'.T.submatrix f f := by
  have gram := primePowerLatDataMetric_eq x U hx v
  exact ⟨(primePowerWrittenWeylMetric_eq hT hOne x.2 _ e).trans (by rw [gram]; rfl),
    (primePowerWrittenWeylMetric_eq hT hOne x.2 _ f).trans (by rw [gram]; rfl)⟩

end PrimeFiltration
