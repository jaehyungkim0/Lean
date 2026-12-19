import PrimeFiltration.PeriodImprovementDraw
import PrimeFiltration.PeriodCalculusAccept

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module

variable {n r u δ g j p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}
    [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1000000 in
theorem writtenImprovementDrawTest_iff (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (ρ : ℚ) (ξ : Fin r → Fin n → ℚ) :
    let C := calculus U hg j
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let H := writtenWeylMetric T x.2 (j • ω δ g) f
    periodRoundingAccept T (rationalTableauFlagLift e f) (ρ • H) 0 ξ ↔
      AbsLe (C.lift₀ (fun i => θ.equivFun.symm (ξ (e.symm i)))) ((ρ : E) • C.L'.T) := by
  intro C T H
  have metric : H.map θ.equivFun.symm = C.L'.T.submatrix f f := by
    have eq := writtenWeylMetric_eq hz pres size x.2 (j • ω δ g) f
    dsimp only at eq
    rw [writtenLatDataMetric_eq x U hx v₀] at eq
    exact eq
  have cap : ((ρ • H).map θ.equivFun.symm) = ((ρ : E) • C.L'.T).submatrix f f := by
    apply Matrix.ext
    intro a b
    change θ.equivFun.symm (ρ • H a b) = (ρ : E) * C.L'.T (f a) (f b)
    rw [map_smul, Rat.smul_def]
    exact congrArg _ (congrFun₂ metric a b)
  have test := periodRoundingAccept_iff hz pres size realField (rationalTableauFlagLift e f)
    (ρ • H) 0 ξ _ (rationalTableauFlagLift_eq U hg e f)
  dsimp only at test
  simp only [Pi.zero_apply, map_zero, sub_zero, cap] at test
  exact test.trans (periodAbsLe_submatrix_iff f _ _)

end PrimeFiltration.OneField
