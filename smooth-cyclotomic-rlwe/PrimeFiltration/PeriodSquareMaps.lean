import PrimeFiltration.PeriodFilteredRoundingMaps
import PrimeFiltration.PeriodSquareTolerance

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Square QL.Maps Matrix NumberField

variable {δ r u : ℕ} {ν : Shape δ} (a : Path ν ν)
  (e : Fin r ≃ SST ν) (f : Fin u ≃ SST a.shape)

noncomputable def rationalSquareRoundingLift : Fin (r+r) → Fin (r+r) → Fin u → ℚ :=
  fun i j k =>
    ((ofPairs ((ssMap a.R) (f k))).dilation) (roundingBlockCoordinates e i) (roundingBlockCoordinates e j)

noncomputable def rationalSquareRoundingTheta : Fin r → Fin r → Fin u → ℚ :=
  let M := ssMap a.R * (varpiZ Path.R a).map Int.cast
  fun i j k => 2 * M (f k) (e i,e j)

noncomputable def rationalSquareRoundingComp : Fin u → Fin r → Fin r → ℚ :=
  fun k i j => compMat a.R (e i,e j) (f k)

variable {F : Type} [Field F] [NumberField F] [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 700000 in
omit [Part3.Apps] [Pow2Rule] in
theorem rationalSquareRoundingLift_eq (U : LatData F (Fin δ)) (x : Fin u → F)
    (i j : Fin (r+r)) :
    reindexRoundingLift ((rootFiltered U (varpi Path.R F)).hatLift a) f (roundingBlockCoordinates e) x i j =
      ∑ k, (rationalSquareRoundingLift a e f i j k : F) * x k := by
  let R := ssMap a.R
  let i' := roundingBlockCoordinates e i
  let j' := roundingBlockCoordinates e j
  change ((ofPairs ((x ∘ f.symm) ᵥ* R.map Rat.cast)).dilation i' j') =
    ∑ k, (((ofPairs (R (f k))).dilation) i' j' : F) * x k
  cases i' <;> cases j' <;>
    simp only [dilation, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, transpose_apply, Matrix.zero_apply, Rat.cast_zero, zero_mul,
      Finset.sum_const_zero, ofPairs_apply, vecMul, dotProduct, Matrix.map_apply, Function.comp_apply]
  all_goals
    rw [← f.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    rw [f.symm_apply_apply, mul_comm]

set_option maxHeartbeats 700000 in
omit [Part3.Apps] [Pow2Rule] in
theorem rationalSquareRoundingTheta_eq (U : LatData F (Fin δ)) (x : Fin u → F)
    (i j : Fin r) :
    (rootFiltered U (varpi Path.R F)).theta a (x ∘ f.symm) (e i) (e j) =
      ∑ k, (rationalSquareRoundingTheta a e f i j k : F) * x k := by
  let R := ssMap a.R
  let V := varpiZ Path.R a
  let M := R * V.map (Int.cast : ℤ → ℚ)
  let N := R.map (Rat.castHom F) * V.map (Int.cast : ℤ → F)
  have mapV : (V.map (Int.cast : ℤ → ℚ)).map (Rat.castHom F) = V.map (Int.cast : ℤ → F) := by
    apply Matrix.ext
    intro k l
    simp only [Matrix.map_apply, Rat.coe_castHom, Rat.cast_intCast]
  have mapM : M.map (Rat.castHom F) = N := by
    change (R * V.map (Int.cast : ℤ → ℚ)).map (Rat.castHom F) = _
    rw [Matrix.map_mul, mapV]
  change (2 : F) * formOf N (x ∘ f.symm) (e i) (e j) =
    ∑ k, ((2 * M (f k) (e i,e j) : ℚ) : F) * x k
  simp only [formOf, LinearMap.coe_mk, AddHom.coe_mk, ofPairs_apply, vecMul, dotProduct,
    Function.comp_apply, Rat.cast_mul, Rat.cast_ofNat]
  rw [← mapM, ← f.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [f.symm_apply_apply, Matrix.map_apply, Rat.coe_castHom]
  ring

set_option maxHeartbeats 700000 in
omit [Part3.Apps] [Pow2Rule] in
theorem rationalSquareRoundingComp_eq (U : LatData F (Fin δ))
    (X : Matrix (SST ν) (SST ν) F) (k : Fin u) :
    (rootFiltered U (varpi Path.R F)).comp a X (f k) =
      ∑ i, ∑ j, (rationalSquareRoundingComp a e f k i j : F) * X (e i) (e j) := by
  change (X.uncurry ᵥ* (compMat a.R).map Rat.cast) (f k) = _
  simp only [rationalSquareRoundingComp, vecMul, dotProduct, Matrix.map_apply]
  rw [← (Equiv.prodCongr e e).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact mul_comm _ _

end PrimeFiltration.OneField
