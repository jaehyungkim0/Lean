import PrimeFiltration.PeriodTableauRoundingTrialSpec
import PrimeFiltration.PeriodFilteredRoundingLoop

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Square QL.Shape QL.Descent Matrix Module NumberField
open scoped ENNReal

variable {n δ g j r : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

/-- Round all the requested intrinsic shapes in order, using the actual
written centers and exact acceptance tests. -/
noncomputable def writtenTableauRoundingLoop
    (p : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    Alg SamplingAndCoins (Option (WrittenTableauFunctionals n s)) :=
  filteredRoundingLoop (writtenTableauRoundingTrial p cells x e f B X G ρ) B.sort (fun _ _ _ => 0)

variable {p D : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [IsTotallyReal F]

set_option maxHeartbeats 1300000 in
/-- The written loop returns the intrinsic filtration certificate, with
bounded rejection and validity of every sampling query. -/
theorem writtenTableauRoundingLoop_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hj : 2 ≤ j) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (Y : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) F)
    (written : X.map θ.equivFun.symm = Y.submatrix e e)
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ)
    (major : (a : AlphaEven hg (2*j)) → MForm F (SST a.1.nu))
    (bound : ∀ a ∈ B, (s a)*n ≤ D)
    (good : ∀ a ∈ B, ((calculus U hg j).fil.L a).IsMajorized (major a))
    (a₀ : ∀ a ∈ B, (G a).1.map θ.equivFun.symm = (major a).φ.submatrix (f a) (f a))
    (aG : ∀ a ∈ B, (G a).2.map θ.equivFun.symm = (major a).G.submatrix (f a) (f a))
    (hρ : ∀ a ∈ B, latticeRoundingTheta p (finrank ℚ F) (calculus U hg j).nZ *
      Real.sqrt (major a).s * (calculus U hg j).fil.ε a ≤ ρ a)
    (answers : AllowedAnswers SamplingAndCoins) :
    let C := calculus U hg j
    let alg := writtenTableauRoundingLoop p (writeCells A) x e f B X G ρ
    alg.Abides answers (OnInstance D) (fun opt => ∀ χ ∈ opt,
      C.fil.Passed C.L.T B ρ Y (fun a i => θ.equivFun.symm (χ a ((f a).symm i)))) ∧
    alg.prob gauss (· = none) ≤ 1/4 := by
  let C := calculus U hg j
  let trial := writtenTableauRoundingTrial p (writeCells A) x e f B X G ρ
  let decode (a : AlphaEven hg (2*j)) (u : Fin (s a) → Fin n → ℚ) (i : SST a.1.nu) :=
    θ.equivFun.symm (u ((f a).symm i))
  have localSpec (a : AlphaEven hg (2*j)) (ha : a ∈ B) (χ : WrittenTableauFunctionals n s)
      (ans : AllowedAnswers SamplingAndCoins) :
      (trial a χ).Asks ans (OnInstance D) ∧ (trial a χ).Sure ans (fun o => ∀ u ∈ o,
        (C.fil.L a).Rounded (C.fil.hatLift a) (fromBlocks C.L.T 0 0 C.L.T) (ρ a)
          ((2⁻¹ : F) • C.fil.center B Y (fun b => decode b (χ b)) a) (decode a u))
      ∧ (trial a χ).prob gauss (· = none) ≤ 1/2 :=
    writtenTableauRoundingTrial_spec hz pres size realField x U hx v₀ hj e f B X Y written
      G ρ a χ (major a) (bound a ha) (good a ha) (a₀ a ha) (aG a ha) (hρ a ha) ans
  have checked := filteredRoundingLoop_spec C.fil C.L.T Y ρ B B.sort
    (fun _ => Finset.mem_sort (· ≤ ·)) B.sortedLT_sort.pairwise decode
    (fun _ _ _ => 0) trial answers D localSpec
  exact checked

end PrimeFiltration.OneField
