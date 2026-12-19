import PrimeFiltration.PeriodFieldArithmetic
import QL.P01.Maps.Text

namespace PrimeFiltration.OneField
open QL QL.Square QL.Shape Matrix Module NumberField

/-- Each entry of a rational matrix has constant period coordinates, with
the sign determined by the period coordinates of one. -/
def writeRationalPeriodMatrix {ι κ : Type} (n : ℕ) (M : Matrix ι κ ℚ) :
    Matrix ι κ (Fin n → ℚ) := fun a b _ => -M a b

theorem writeRationalPeriodMatrix_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {ι κ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (κ i)]
    [∀ i, Enumeration (ι i)] [∀ i, Enumeration (κ i)]
    [∀ i, Enc.Injective (ι i)] [∀ i, Enc.Injective (κ i)]
    {M : ∀ i, Matrix (ι i) (κ i) ℚ} (hn : PolyEnum Γ fun i => Fin (n i))
    (hi : PolyEnum Γ ι) (hj : PolyEnum Γ κ) (hM : Poly Γ M) :
    Poly Γ fun i => writeRationalPeriodMatrix (n i) (M i) := by
  apply Poly.lam hi
  apply Poly.lam hj.weaken
  apply Poly.lam hn.weaken.weaken
  simp only [writeRationalPeriodMatrix]
  exact ((hM.weaken.weaken.weaken.app Poly.var.weaken.weaken).app Poly.var.weaken).rat_neg

variable {p n δ g j r u : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem writeRationalPeriodMatrix_eq {ι κ : Type} (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (M : Matrix ι κ ℚ) :
    (writeRationalPeriodMatrix n M).map θ.equivFun.symm = M.map (Rat.cast : ℚ → F) := by
  apply Matrix.ext
  intro a b
  change θ.equivFun.symm (fun _ => -M a b) = (M a b : F)
  have eq : (fun _ : Fin n => -M a b) = (M a b) • (fun _ : Fin n => (-1 : ℚ)) := by
    funext t
    simp [Pi.smul_apply]
  rw [eq, map_smul, decode_periodOne hz pres, Rat.smul_def, mul_one]

variable [Part3.Facts] [Part3.Apps] [Pow2Rule]

/-- The upper and lower tableau sets use the order selected by the
written enumeration. The matrix has the column-action orientation. -/
noncomputable def periodCalculusProject (n : ℕ) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) :
    Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ) :=
  writeRationalPeriodMatrix n ((projLowMat hg (2*j)).submatrix
    (Prod.map e e) (Prod.map e e))ᵀ

noncomputable def periodCalculusLift (n : ℕ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g)) :
    Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ) :=
  writeRationalPeriodMatrix n ((ssMap (projSq δ g j)).submatrix e (Prod.map f f))ᵀ

omit [Part3.Facts] in
/-- Decode the written projection to the exact map in the intrinsic
valid calculus. -/
theorem periodCalculusProject_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (U : LatData F (Fin δ))
    (hg : g ∈ Set.Ioo 0 δ) (e : Fin r ≃ SST ((2*j) • ω δ g)) :
    ((periodCalculusProject n hg e).map θ.equivFun.symm)ᵀ =
      (calculus U hg j).projMat.submatrix (Prod.map e e) (Prod.map e e) := by
  rw [periodCalculusProject, writeRationalPeriodMatrix_eq hz pres]
  rfl

omit [Part3.Facts] in
/-- Decode the written lift to the exact tableau lift, after transporting
the argument to intrinsic tableau coordinates. -/
theorem periodCalculusLift_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (U : LatData F (Fin δ))
    (hg : g ∈ Set.Ioo 0 δ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g)) (x : Fin r → F) :
    Matrix.ofPairs ((periodCalculusLift n e f).map θ.equivFun.symm *ᵥ x) =
      ((calculus U hg j).lift₀ (x ∘ e.symm)).submatrix f f := by
  rw [periodCalculusLift, writeRationalPeriodMatrix_eq hz pres]
  apply Matrix.ext
  intro a b
  change (∑ i, ((ssMap (projSq δ g j)) (e i) (f a, f b) : F) * x i) =
    ∑ q, x (e.symm q) * ((ssMap (projSq δ g j)) q (f a, f b) : F)
  rw [← e.sum_comp (fun q => x (e.symm q) * ((ssMap (projSq δ g j)) q (f a, f b) : F))]
  simp only [Equiv.symm_apply_apply, mul_comm]

end PrimeFiltration.OneField
