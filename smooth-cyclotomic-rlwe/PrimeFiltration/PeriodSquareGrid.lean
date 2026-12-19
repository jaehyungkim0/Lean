import PrimeFiltration.PeriodSquareTrial
import PrimeFiltration.PeriodFilteredRoundingInvariant
import PrimeFiltration.PeriodRoundingErrorSize

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Square QL.Shape QL.Maps Matrix Module NumberField

variable {n δ r : ℕ} {ν : Shape δ} {s : Path ν ν → ℕ}

/-- The decoder denominator and a center-independent error envelope for
one intrinsic shape, computed from the same data as its query. -/
noncomputable def writtenSquareGrid (p : ℕ) (cells : List (List ℕ))
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (ρ : Path ν ν → ℚ) (a : Path ν ν) : ℕ × ℚ :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let D := Matrix.of (periodSharpRows p n cells)
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T D (writtenWeylLattice T x a.shape (f a)))
  let H := writtenWeylMetric T x.2 ν e
  let L := rationalSquareRoundingLift a e (f a)
  ((periodLatticeAnswerMatrix T E).den,
    writtenRoundingErrorEnvelope T D L (writtenRoundingCap (ρ a) H))

theorem writtenSquareGrid_pos (p : ℕ) (cells : List (List ℕ))
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (ρ : Path ν ν → ℚ) (a : Path ν ν) :
    0 < (writtenSquareGrid p cells x e f ρ a).1 :=
  Matrix.den_pos _

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1600000 in
theorem writtenSquareTrial_grid (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ))
    (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (G : WrittenSquareMajorants n s) (ρ : Path ν ν → ℚ)
    (a : Path ν ν) (χ : WrittenSquareFunctionals n s) (answers : AllowedAnswers SamplingAndCoins) :
    let trial := writtenSquareTrial p (writeCells A) x e f X G ρ a χ
    let bound := writtenSquareGrid p (writeCells A) x e f ρ a
    let c := writtenFilteredCenter Finset.univ X (fun b => rationalSquareRoundingTheta b e (f b))
      (fun b => rationalSquareRoundingComp b e (f b)) χ a
    trial.Sure answers fun o => ∀ y ∈ o, ∀ k t, (y k t).den ∣ bound.1 ∧ |y k t-c k t| ≤ bound.2 := by
  let C := rootFiltered (ν := ν) U (varpi Path.R F)
  let V := valid_rootFiltered U (isProj_varpi (decompHyp_path ν ν).hom U)
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D := Matrix.of (periodSharpRows p n (writeCells A))
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T D (writtenWeylLattice T x a.shape (f a)))
  let H := writtenWeylMetric T x.2 ν e
  let cap := writtenRoundingCap (ρ a) H
  let L := rationalSquareRoundingLift a e (f a)
  let c := writtenFilteredCenter Finset.univ X (fun b => rationalSquareRoundingTheta b e (f b))
    (fun b => rationalSquareRoundingComp b e (f b)) χ a
  let q := roundingBlockCoordinates e
  let M := fromBlocks (U.weylN ν).T 0 0 (U.weylN ν).T
  have rd := V.roundingData (U.weyl ν).over a (m := (mRoot δ ν.cols : ℝ))
    (by exact_mod_cast one_le_mRoot δ ν.cols)
    (fun v => by exact_mod_cast card_Z_rootFiltered U (isProj_varpi (decompHyp_path ν ν).hom U) a v)
  have liftInj := (reindexNLat_roundingData (C.L a) (C.hatLift a) M (f a) q rd).inj
  have hinj : Function.Injective (roundingLiftMatrix L).mulVec :=
    roundingLiftMatrix_injective L _ (rationalSquareRoundingLift_eq a e (f a) U) liftInj
  dsimp only [writtenSquareTrial, writtenSquareGrid]
  rw [readPeriodCells_write]
  intro opt out y get k t
  have grid := writtenLatticeRoundingAlg_grid p T E (G a).1 (G a).2 c L cap answers opt out y get
  exact ⟨grid.1 k t, writtenRoundingErrorEnvelope_bound hz pres size L hinj cap c y grid.2 k t⟩

end PrimeFiltration.OneField
