import PrimeFiltration.PeriodFilteredRoundingMaps
import PrimeFiltration.PeriodLatticeRoundingTest

namespace PrimeFiltration.OneField
open QL QL.Square QL.Shape Matrix NumberField Module

variable {α : Type} [LinearOrder α] {n r : ℕ} {s : α → ℕ}

/-- Subtract the earlier triangular replacements from the written target,
then take one half of the requested component. -/
def writtenFilteredCenter (B : Finset α) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (L : (b : α) → Fin r → Fin r → Fin (s b) → ℚ)
    (P : (b : α) → Fin (s b) → Fin r → Fin r → ℚ)
    (χ : (b : α) → Fin (s b) → Fin n → ℚ) (a : α) : Fin (s a) → Fin n → ℚ :=
  let residual := X - ∑ b ∈ B with b < a, periodRoundingLift (L b) (χ b)
  fun k t => (1/2 : ℚ) * ∑ i, ∑ j, P a k i j * residual i j t

variable {δ g j : ℕ} {hg : g ∈ Set.Ioo 0 δ}
    {F : Type} [Field F] [NumberField F] [Part3.Apps] [Pow2Rule]

/-- Recomputing a center from the earlier written functionals agrees
with `Filtered.center` on the actual square-descent filtration. -/
theorem writtenTableauRoundingCenter_eq (U : LatData F (Fin δ)) (θ : Basis (Fin n) ℚ F)
    {s : AlphaEven hg (2*j) → ℕ} (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (Y : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) F)
    (written : X.map θ.equivFun.symm = Y.submatrix e e)
    (χ : (a : AlphaEven hg (2*j)) → Fin (s a) → Fin n → ℚ)
    (a : AlphaEven hg (2*j)) (k : Fin (s a)) :
    let T := fun b => rationalTableauRoundingTheta b e (f b)
    let P := fun b => rationalTableauRoundingComp b e (f b)
    let decoded := fun b i => θ.equivFun.symm (χ b ((f b).symm i))
    θ.equivFun.symm (writtenFilteredCenter B X T P χ a k) =
      ((2⁻¹ : F) • (calculus U hg j).fil.center B Y decoded a) (f a k) := by
  let C := (calculus U hg j).fil
  let T := fun b => rationalTableauRoundingTheta b e (f b)
  let P := fun b => rationalTableauRoundingComp b e (f b)
  let decoded := fun b i => θ.equivFun.symm (χ b ((f b).symm i))
  let Z := X - ∑ b ∈ B with b < a, periodRoundingLift (T b) (χ b)
  let W := Y - ∑ b ∈ B with b < a, C.theta b (decoded b)
  have residual (i l : Fin r) : θ.equivFun.symm (Z i l) = W (e i) (e l) := by
    change θ.equivFun.symm (X i l - (∑ b ∈ B with b < a, periodRoundingLift (T b) (χ b)) i l) =
      W (e i) (e l)
    simp only [W, Matrix.sub_apply, map_sub, Matrix.sum_apply, map_sum]
    rw [show θ.equivFun.symm (X i l) = Y (e i) (e l) from congrFun₂ written i l]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := congrFun₂ (decode_periodRoundingLift θ (T b) (χ b)) i l
    exact h.trans (rationalTableauRoundingTheta_eq b e (f b) U
      (fun k => θ.equivFun.symm (χ b k)) i l).symm
  have eq : writtenFilteredCenter B X T P χ a k =
      (1/2 : ℚ) • ∑ i, ∑ l, P a k i l • Z i l := by
    funext t
    simp [writtenFilteredCenter, Z]
  change θ.equivFun.symm (writtenFilteredCenter B X T P χ a k) =
      (2⁻¹ : F) * C.comp a W (f a k)
  rw [eq, map_smul, map_sum, Rat.smul_def,
    rationalTableauRoundingComp_eq a e (f a) U W k]
  have half : ((1/2 : ℚ) : F) = 2⁻¹ := by norm_num
  rw [half]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, Rat.smul_def, residual]

end PrimeFiltration.OneField
