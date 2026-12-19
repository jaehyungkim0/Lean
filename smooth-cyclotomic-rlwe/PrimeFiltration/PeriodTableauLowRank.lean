import PrimeFiltration.PeriodTableauLoop
import PrimeFiltration.PeriodTableauTerminalProgramSpec
import PrimeFiltration.PeriodTableauShiftedForm

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Square QL.Shape QL.Descent Matrix Module NumberField
open scoped ENNReal MatrixOrder

variable {n δ g j r u : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

/-- The complete low-rank covariance and terminal rounding attempt in
the oracle model, with its stopping count computed from the shape. -/
noncomputable def writtenTableauLowRankTrial
    (p : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (half : Fin u ≃ SST (j • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (lam : ℚ) (F Ψ K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (major : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    let Mat := Matrix (Fin r) (Fin r) (Fin n → ℚ)
    Alg SamplingAndCoins (Option (Mat × Mat)) :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let H := writtenWeylMetric T x.2 ((2*j) • ω δ g) e
  let K₁ := writtenTableauShiftedForm lam H K
  let batch := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
  let R := tableauRoundCount r (cLow δ)
  (tableauHistoryLoop p (3*lam) cells x hg e half K₁ R).andThen
    fun hist => writtenTableauTerminalAlg p batch cells x e f (tableauShift lam r) F Ψ K₁ hist major ρ

/-- A bounded amplification of the complete low-rank attempt. -/
noncomputable def writtenTableauLowRank
    (p : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (half : Fin u ≃ SST (j • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (lam : ℚ) (F Ψ K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (major : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    let Mat := Matrix (Fin r) (Fin r) (Fin n → ℚ)
    Alg SamplingAndCoins (Option (Mat × Mat)) :=
  Alg.tries 3 (writtenTableauLowRankTrial p cells x e half f lam F Ψ K major ρ)

end PrimeFiltration.OneField
