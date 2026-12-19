import PrimeFiltration.PeriodTableauRoundingTrialSpec
import PrimeFiltration.PeriodFilteredRoundingInvariant
import PrimeFiltration.PeriodRoundingErrorSize

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Square QL.Shape QL.Descent Matrix Module NumberField

variable {n δ g j r : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

/-- The decoder denominator and a center-independent error envelope for
one intrinsic shape, computed from the same data as its query. -/
noncomputable def writtenTableauRoundingGrid (p : ℕ) (cells : List (List ℕ))
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (ρ : AlphaEven hg (2*j) → ℚ) (a : AlphaEven hg (2*j)) : ℕ × ℚ :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let D := Matrix.of (periodSharpRows p n cells)
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T D (writtenWeylLattice T x a.1.nu (f a)))
  let H := writtenWeylMetric T x.2 ((2*j) • ω δ g) e
  let L := rationalTableauRoundingLift a e (f a)
  ((periodLatticeAnswerMatrix T E).den,
    writtenRoundingErrorEnvelope T D L (writtenRoundingCap (ρ a) H))

theorem writtenTableauRoundingGrid_pos (p : ℕ) (cells : List (List ℕ))
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (ρ : AlphaEven hg (2*j) → ℚ) (a : AlphaEven hg (2*j)) :
    0 < (writtenTableauRoundingGrid p cells x e f ρ a).1 :=
  Matrix.den_pos _

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [IsTotallyReal F]

set_option maxHeartbeats 1600000 in
theorem writtenTableauRoundingTrial_grid (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ)
    (a : AlphaEven hg (2*j)) (χ : WrittenTableauFunctionals n s) (answers : AllowedAnswers SamplingAndCoins) :
    let trial := writtenTableauRoundingTrial p (writeCells A) x e f B X G ρ a χ
    let bound := writtenTableauRoundingGrid p (writeCells A) x e f ρ a
    let c := writtenFilteredCenter B X (fun b => rationalTableauRoundingTheta b e (f b))
      (fun b => rationalTableauRoundingComp b e (f b)) χ a
    trial.Sure answers fun o => ∀ y ∈ o, ∀ k t, (y k t).den ∣ bound.1 ∧ |y k t-c k t| ≤ bound.2 := by
  let C := calculus U hg j
  let V := valid_calculus U hg j hj
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D := Matrix.of (periodSharpRows p n (writeCells A))
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T D (writtenWeylLattice T x a.1.nu (f a)))
  let H := writtenWeylMetric T x.2 ((2*j) • ω δ g) e
  let cap := writtenRoundingCap (ρ a) H
  let L := rationalTableauRoundingLift a e (f a)
  let c := writtenFilteredCenter B X (fun b => rationalTableauRoundingTheta b e (f b))
    (fun b => rationalTableauRoundingComp b e (f b)) χ a
  let q := roundingBlockCoordinates e
  let M := fromBlocks C.L.T 0 0 C.L.T
  have rd := V.filtered.roundingData C.L.over a (m := C.nZ)
    (by exact_mod_cast V.one_le_nZ) (fun v => by exact_mod_cast V.card_Z a v)
  have liftInj := (reindexNLat_roundingData (C.fil.L a) (C.fil.hatLift a) M (f a) q rd).inj
  have hinj : Function.Injective (roundingLiftMatrix L).mulVec :=
    roundingLiftMatrix_injective L _ (rationalTableauRoundingLift_eq a e (f a) U) liftInj
  dsimp only [writtenTableauRoundingTrial, writtenTableauRoundingGrid]
  rw [readPeriodCells_write]
  intro opt out y get k t
  have grid := writtenLatticeRoundingAlg_grid p T E (G a).1 (G a).2 c L cap answers opt out y get
  exact ⟨grid.1 k t, writtenRoundingErrorEnvelope_bound hz pres size L hinj cap c y grid.2 k t⟩

end PrimeFiltration.OneField
