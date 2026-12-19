import PrimeFiltration.PeriodQuadricLowData
import PrimeFiltration.PeriodQuadricResult

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square Matrix

variable {n r u δ g j : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

/-- Run the flag-functional, low-order and high-order stages of the
written quadric, with a bounded number of attempts at each stage. -/
noncomputable def writtenQuadric [Part3.Apps] [Pow2Rule] (p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (a₀ G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (m : ℚ)
    (pieces : WrittenTableauMajorants n s) (scales : AlphaEven hg (2*j) → ℚ) :
    let M := Matrix (Fin r) (Fin r) (Fin n → ℚ)
    Alg SamplingAndCoins (Option ((Fin r → Fin n → ℚ) × M × M)) :=
  let I := periodQuadricCenterScale Θ m
  let lam := periodQuadricLevel Θ m
  let ρ := writtenQuadricTolerances p n hg j scales
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let B := writtenWeylMetric T x.2 (j • ω δ g) f
  (Alg.tries 3 (writtenQuadricFlagFunctional p cells x e f I a₀ G)).andThen fun χ =>
    let forms := writtenQuadricForms T B e f I χ
    let low := writtenTableauRoundingLoop p cells x e part (writtenQuadricLowSet hg j)
      (lam • (forms.1 - forms.2)) pieces ρ
    low.andThen fun η =>
      let d := writtenQuadricLowData e part lam forms.1 forms.2 η
      (Alg.tries 3 (writtenTableauLowRank p cells x e f part lam d.1 d.2.1 d.2.2 pieces ρ)).bind
        fun o => Alg.step [] (o.map fun output => (χ, output))

end PrimeFiltration.OneField
