import PrimeFiltration.SmoothTotientTableauRounding
import PrimeFiltration.TableRoundingGrid
import PrimeFiltration.PeriodTableauRoundingGrid
import PrimeFiltration.PeriodFilteredRoundingInvariant
import PrimeFiltration.PeriodRoundingErrorSize

namespace PrimeFiltration
open QL QL.P01 QL.Square QL.Shape QL.Descent Matrix Module NumberField OneField

variable {n δ g j r : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

/-- The decoder denominator and a center-independent error envelope for
one intrinsic shape, computed from the same data as its query. -/
noncomputable def smoothTableauRoundingGrid (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (ρ : AlphaEven hg (2*j) → ℚ) (a : AlphaEven hg (2*j)) : ℕ × ℚ :=
  let D := primePowerSharpRows T
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T D (tableWrittenWeylLattice T one x a.1.nu (f a)))
  let H := tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e
  let L := rationalTableauRoundingLift a e (f a)
  ((tableLatticeAnswerMatrix T E).den,
    tableRoundingErrorEnvelope T one L (writtenRoundingCap (ρ a) H))

theorem smoothTableauRoundingGrid_pos (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (ρ : AlphaEven hg (2*j) → ℚ) (a : AlphaEven hg (2*j)) :
    0 < (smoothTableauRoundingGrid T one x e f ρ a).1 :=
  Matrix.den_pos _

variable {p : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1600000 in
theorem smoothTableauRoundingTrial_grid (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ)
    (a : AlphaEven hg (2*j)) (χ : WrittenTableauFunctionals n s) (answers : AllowedAnswers SamplingAndCoins) :
    let trial := smoothTableauRoundingTrial p T one x e f B X G ρ a χ
    let bound := smoothTableauRoundingGrid T one x e f ρ a
    let c := writtenFilteredCenter B X (fun b => rationalTableauRoundingTheta b e (f b))
      (fun b => rationalTableauRoundingComp b e (f b)) χ a
    trial.Sure answers fun o => ∀ y ∈ o, ∀ k t, (y k t).den ∣ bound.1 ∧ |y k t-c k t| ≤ bound.2 := by
  let C := calculus U hg j
  let V := valid_calculus U hg j hj
  let D := primePowerSharpRows T
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T D (tableWrittenWeylLattice T one x a.1.nu (f a)))
  let H := tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e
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
  dsimp only [smoothTableauRoundingTrial, smoothTableauRoundingGrid]
  intro opt out y get k t
  have grid := smoothLatticeRoundingAlg_grid p T E (G a).1 (G a).2 c L cap answers opt out y get
  exact ⟨grid.1 k t, tableRoundingErrorEnvelope_bound hT one hOne L hinj cap c y grid.2 k t⟩

end PrimeFiltration
