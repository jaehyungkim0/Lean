import PrimeFiltration.PeriodTableauRoundingLoop
import PrimeFiltration.PeriodTableauTerminalData

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Square QL.Shape QL.Descent Matrix Module NumberField
open scoped ENNReal MatrixOrder

variable {n δ g j r : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

/-- The upper segment in the actual tableau order. -/
noncomputable def writtenTableauHighSet (hg : g ∈ Set.Ioo 0 δ) (j : ℕ) : Finset (AlphaEven hg (2*j)) :=
  Finset.univ.filter fun a => eStar (tg δ g) ≤ a.1.size

/-- The rounded correction in the numbered tableau basis. -/
noncomputable def writtenTableauRounded
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (χ : WrittenTableauFunctionals n s) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  ∑ a ∈ B, periodRoundingLift (rationalTableauRoundingTheta a e (f a)) (χ a)

theorem writtenTableauRounded_eq {E : Type} [Field E] [NumberField E] [Part3.Apps] [Pow2Rule]
    (U : LatData E (Fin δ)) (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (χ : WrittenTableauFunctionals n s) :
    (writtenTableauRounded e f B χ).map θ.equivFun.symm =
      ((calculus U hg j).fil.rounded B (fun a i => θ.equivFun.symm (χ a ((f a).symm i)))).submatrix e e := by
  apply Matrix.ext
  intro i l
  change θ.equivFun.symm ((∑ a ∈ B, periodRoundingLift (rationalTableauRoundingTheta a e (f a)) (χ a)) i l) =
    (∑ a ∈ B, (calculus U hg j).fil.theta a (fun u => θ.equivFun.symm (χ a ((f a).symm u)))) (e i) (e l)
  simp only [Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrFun₂ (decode_periodRoundingLift θ (rationalTableauRoundingTheta a e (f a)) (χ a)) i l
  exact h.trans (rationalTableauRoundingTheta_eq a e (f a) U
    (fun k => θ.equivFun.symm (χ a k)) i l).symm

/-- Finish a covariance history with bounded high-shape rounding, returning
the written integral correction and its written trace majorant. -/
noncomputable def writtenTableauTerminalAlg
    (p batch : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (lam₀ : ℚ) (F Ψ K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (history : List (Matrix (Fin r) (Fin r) (Fin n → ℚ)))
    (major : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    let Mat := Matrix (Fin r) (Fin r) (Fin n → ℚ)
    Alg SamplingAndCoins (Option (Mat × Mat)) :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let H := writtenWeylMetric T x.2 ((2*j) • ω δ g) e
  let P := rationalTableauProject hg e
  let B := writtenTableauHighSet hg j
  let X := writtenTableauTerminalTarget P lam₀ H F Ψ K history
  let Q := (recomputeTableauState P K history).2
  (writtenTableauRoundingLoop p cells x e f B X major ρ).bind fun o =>
    Alg.step [] (o.map fun χ =>
      let integral := F + writtenTableauRounded e f B χ
      (integral, ((2 * (history.length * batch) : ℕ) : ℚ) • Q +
        ((2*r : ℕ) : ℚ) • (integral + Ψ - Q)))

end PrimeFiltration.OneField
