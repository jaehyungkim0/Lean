import PrimeFiltration.PeriodSquareMaps
import PrimeFiltration.PeriodFilteredRoundingCenter

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Square QL.Maps Matrix Module NumberField

variable {δ n r : ℕ} {ν : Shape δ} {F : Type} [Field F] [NumberField F]

/-- Period arithmetic for the center on the exact, ordered path filtration. -/
theorem writtenSquareCenter_eq (U : LatData F (Fin δ)) (θ : Basis (Fin n) ℚ F)
    {s : Path ν ν → ℕ} (e : Fin r ≃ SST ν) (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (X : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (Y : Matrix (SST ν) (SST ν) F)
    (written : X.map θ.equivFun.symm = Y.submatrix e e)
    (χ : (a : Path ν ν) → Fin (s a) → Fin n → ℚ) (a : Path ν ν) (k : Fin (s a)) :
    let C := rootFiltered (ν := ν) U (varpi Path.R F)
    let T := fun b => rationalSquareRoundingTheta b e (f b)
    let P := fun b => rationalSquareRoundingComp b e (f b)
    let decoded := fun b i => θ.equivFun.symm (χ b ((f b).symm i))
    θ.equivFun.symm (writtenFilteredCenter Finset.univ X T P χ a k) =
      ((2⁻¹ : F) • C.center Finset.univ Y decoded a) (f a k) := by
  let C := rootFiltered (ν := ν) U (varpi Path.R F)
  let T := fun b => rationalSquareRoundingTheta b e (f b)
  let P := fun b => rationalSquareRoundingComp b e (f b)
  let decoded := fun b i => θ.equivFun.symm (χ b ((f b).symm i))
  let B : Finset (Path ν ν) := Finset.univ
  let M := X - ∑ b ∈ B with b < a, periodRoundingLift (T b) (χ b)
  let W := Y - ∑ b ∈ B with b < a, C.theta b (decoded b)
  have residual (i l : Fin r) : θ.equivFun.symm (M i l) = W (e i) (e l) := by
    change θ.equivFun.symm (X i l - (∑ b ∈ B with b < a, periodRoundingLift (T b) (χ b)) i l) =
      W (e i) (e l)
    simp only [W, Matrix.sub_apply, map_sub, Matrix.sum_apply, map_sum]
    rw [show θ.equivFun.symm (X i l) = Y (e i) (e l) from congrFun₂ written i l]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := congrFun₂ (decode_periodRoundingLift θ (T b) (χ b)) i l
    exact h.trans (rationalSquareRoundingTheta_eq b e (f b) U
      (fun k => θ.equivFun.symm (χ b k)) i l).symm
  have eq : writtenFilteredCenter B X T P χ a k =
      (1/2 : ℚ) • ∑ i, ∑ l, P a k i l • M i l := by
    funext t
    simp [writtenFilteredCenter, M]
  change θ.equivFun.symm (writtenFilteredCenter B X T P χ a k) =
      (2⁻¹ : F) * C.comp a W (f a k)
  rw [eq, map_smul, map_sum, Rat.smul_def, rationalSquareRoundingComp_eq a e (f a) U W k]
  have half : ((1/2 : ℚ) : F) = 2⁻¹ := by norm_num
  rw [half]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Rat.smul_def, residual]

end PrimeFiltration.OneField
