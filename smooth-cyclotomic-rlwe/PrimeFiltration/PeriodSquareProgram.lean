import PrimeFiltration.PeriodSquareTrial
import PrimeFiltration.PeriodFilteredRoundingLoop

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module NumberField
open scoped ENNReal

variable {n δ r : ℕ} {ν : Shape δ} {s : Path ν ν → ℕ}

noncomputable def writtenSquareTolerances [Part3.Apps] (p n : ℕ) (ν : Shape δ)
    (scales : Path ν ν → ℚ) : Path ν ν → ℚ :=
  fun a => writtenSquareTolerance p n (mRoot δ ν.cols) (epsRootSq a) (scales a)

noncomputable def writtenSquareRounded (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (χ : WrittenSquareFunctionals n s) : WrittenCovariance (n := n) (r := r) :=
  ∑ a, periodRoundingLift (rationalSquareRoundingTheta a e (f a)) (χ a)

/-- The actual bounded square-root step over the written period field. -/
noncomputable def writtenSquare [Part3.Apps] [Pow2Rule] (p : ℕ) (cells : List (List ℕ))
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ν) (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (G : WrittenSquareMajorants n s) (scale : Path ν ν → ℚ) :
    Alg SamplingAndCoins (Option (WrittenCovariance (n := n) (r := r) ×
      WrittenCovariance (n := n) (r := r) × ℚ)) :=
  let table := periodMultiplicationTable p (readPeriodCells n cells)
  let H := writtenWeylMetric table x.2 ν e
  let ρ := writtenSquareTolerances p n ν scale
  let X := nearX (∑ a, ρ a)
  let run := filteredRoundingLoop (writtenSquareTrial p cells x e f ((X/2 : ℚ) • H) G ρ)
    (Finset.univ : Finset (Path ν ν)).sort (fun _ _ _ => 0)
  run.andThen fun χ =>
    let B := writtenSquareRounded e f χ
    let b := 5/4 * X * (r : ℚ)
    Alg.step [] (some (B + Bᵀ, b • H, b))

variable {F : Type} [Field F] [NumberField F]

theorem writtenSquareRounded_eq (U : LatData F (Fin δ)) (θ : Basis (Fin n) ℚ F)
    (e : Fin r ≃ SST ν) (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (χ : WrittenSquareFunctionals n s) :
    let C := rootFiltered (ν := ν) U (varpi Path.R F)
    let decoded := fun b i => θ.equivFun.symm (χ b ((f b).symm i))
    let B := writtenSquareRounded e f χ
    (B+Bᵀ).map θ.equivFun.symm = (C.sqrtForm decoded).submatrix e e := by
  intro C decoded B
  have direct (i j : Fin r) : θ.equivFun.symm (B i j) = C.rounded Finset.univ decoded (e i) (e j) := by
    simp only [B, writtenSquareRounded, Filtered.rounded, Matrix.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact (congrFun₂
      (decode_periodRoundingLift θ (rationalSquareRoundingTheta a e (f a)) (χ a)) i j).trans
      (rationalSquareRoundingTheta_eq a e (f a) U (fun k => θ.equivFun.symm (χ a k)) i j).symm
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.add_apply, map_add, transpose_apply, Matrix.submatrix_apply,
    Filtered.sqrtForm, direct]

end PrimeFiltration.OneField
