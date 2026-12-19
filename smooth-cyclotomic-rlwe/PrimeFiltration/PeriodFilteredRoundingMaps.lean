import PrimeFiltration.PeriodTableauTerminal
import PrimeFiltration.PeriodNormRoundingReindex

namespace PrimeFiltration.OneField
open QL QL.Square QL.Shape QL.Maps Matrix NumberField

/-- Number the two blocks used by the dilation accept test. -/
def roundingBlockCoordinates {I : Type} {r : ℕ} (e : Fin r ≃ I) : Fin (r+r) ≃ I ⊕ I :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr e e)

variable {δ g j r u : ℕ} {hg : g ∈ Set.Ioo 0 δ}
  (α : AlphaEven hg (2*j))
  (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST α.1.nu)

/-- Rational coefficients of the dilation of the intrinsic lift. -/
noncomputable def rationalTableauRoundingLift : Fin (r+r) → Fin (r+r) → Fin u → ℚ :=
  fun a b k =>
    ((ofPairs ((ssMap α.1.R) (f k))).dilation) (roundingBlockCoordinates e a) (roundingBlockCoordinates e b)

/-- Rational coefficients of the integral triangular replacement map. -/
noncomputable def rationalTableauRoundingTheta : Fin r → Fin r → Fin u → ℚ :=
  let M := ssMap α.1.R * (varpiZ Alpha.R α.1).map Int.cast
  fun a b k => M (f k) (e a,e b) + M (f k) (e b,e a)

/-- Rational coefficients of the component extraction map. -/
noncomputable def rationalTableauRoundingComp : Fin u → Fin r → Fin r → ℚ :=
  fun k a b => compMat α.1.R (e a,e b) (f k)

variable {F : Type} [Field F] [NumberField F] [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1200000 in
theorem rationalTableauRoundingLift_eq (U : LatData F (Fin δ)) (x : Fin u → F)
    (a b : Fin (r+r)) :
    reindexRoundingLift ((calculus U hg j).fil.hatLift α) f (roundingBlockCoordinates e) x a b =
      ∑ k, (rationalTableauRoundingLift α e f a b k : F) * x k := by
  let R := ssMap α.1.R
  let a' := roundingBlockCoordinates e a
  let b' := roundingBlockCoordinates e b
  change (((ofPairs ((x ∘ f.symm) ᵥ* R.map Rat.cast)).dilation) a' b') =
    ∑ k, (((ofPairs (R (f k))).dilation) a' b' : F) * x k
  cases a' <;> cases b' <;>
    simp only [dilation, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, transpose_apply, Matrix.zero_apply, Rat.cast_zero, zero_mul,
      Finset.sum_const_zero, ofPairs_apply, vecMul, dotProduct, Matrix.map_apply, Function.comp_apply]
  all_goals
    rw [← f.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    rw [f.symm_apply_apply, mul_comm]

omit [Part3.Apps] [Pow2Rule] in
private theorem squareTheta_coeff {I J L : Type} [Fintype I] [Fintype J]
    [Fintype L] (R : Matrix I (L × L) ℚ) (V : Matrix (L × L) (L × L) ℤ)
    (f : J ≃ I) (x : J → F) (a b : L) :
    let M := R * V.map (Int.cast : ℤ → ℚ)
    let N := R.map (Rat.cast : ℚ → F) * V.map (Int.cast : ℤ → F)
    (formOf N (x ∘ f.symm) + formOf (N.submatrix id Prod.swap) (x ∘ f.symm)) a b =
      ∑ k, ((M (f k) (a,b) + M (f k) (b,a) : ℚ) : F) * x k := by
  let M := R * V.map (Int.cast : ℤ → ℚ)
  let N := R.map (Rat.cast : ℚ → F) * V.map (Int.cast : ℤ → F)
  have mapV : (V.map (Int.cast : ℤ → ℚ)).map (Rat.castHom F) = V.map (Int.cast : ℤ → F) := by
    apply Matrix.ext
    intro i l
    simp only [Matrix.map_apply, Rat.coe_castHom, Rat.cast_intCast]
  have hM : M.map (Rat.castHom F) = N := by
    change (R * V.map (Int.cast : ℤ → ℚ)).map (Rat.castHom F) = _
    rw [Matrix.map_mul, mapV]
    rfl
  change (formOf N (x ∘ f.symm) + formOf (N.submatrix id Prod.swap) (x ∘ f.symm)) a b = _
  simp only [Matrix.add_apply, formOf, LinearMap.coe_mk, AddHom.coe_mk, ofPairs_apply,
    vecMul, dotProduct, submatrix_apply, id_eq, Prod.swap_prod_mk, Function.comp_apply,
    Rat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [← hM]
  have eval (a b : L) :
      (∑ i, x (f.symm i) * (M.map (Rat.castHom F)) i (a,b)) =
        ∑ k, (M (f k) (a,b) : F) * x k := by
    rw [← f.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [f.symm_apply_apply, mul_comm]
    rfl
  rw [eval, eval]

set_option maxHeartbeats 650000 in
theorem rationalTableauRoundingTheta_eq (U : LatData F (Fin δ)) (x : Fin u → F)
    (a b : Fin r) :
    (calculus U hg j).fil.theta α (x ∘ f.symm) (e a) (e b) =
      ∑ k, (rationalTableauRoundingTheta α e f a b k : F) * x k := by
  exact squareTheta_coeff (ssMap α.1.R) (varpiZ Alpha.R α.1) f x (e a) (e b)

set_option maxHeartbeats 1200000 in
theorem rationalTableauRoundingComp_eq (U : LatData F (Fin δ))
    (X : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) F) (k : Fin u) :
    (calculus U hg j).fil.comp α X (f k) =
      ∑ a, ∑ b, (rationalTableauRoundingComp α e f k a b : F) * X (e a) (e b) := by
  change (X.uncurry ᵥ* (compMat α.1.R).map Rat.cast) (f k) = _
  simp only [rationalTableauRoundingComp, vecMul, dotProduct, Matrix.map_apply]
  rw [← (Equiv.prodCongr e e).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact mul_comm _ _

end PrimeFiltration.OneField
