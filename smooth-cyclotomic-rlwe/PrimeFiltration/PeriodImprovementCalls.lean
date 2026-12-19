import PrimeFiltration.PeriodImprovementComplete
import PrimeFiltration.PeriodImprovementQueryShape

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module

def WrittenImprovementCalls {n : ℕ} (p Θ D : ℕ) : (WrittenImprovementSig n).Query → Prop :=
  Sum.elim (OnInstance D) (WrittenImprovementPlaneInput p Θ)

theorem writtenImprovementTrial_asks {n r u δ g j D : ℕ} [Part3.Apps] [Pow2Rule]
    (p Θ : ℕ) (hp : 0 < p) (hΘ : 0 < Θ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) (ans : AllowedAnswers (WrittenImprovementSig n))
    (draw : (writtenImprovementDraw p Θ cells x e f s q G χ).Asks (fun a => ans (.inl a)) (OnInstance D)) :
    (writtenImprovementTrial p Θ cells x e f a₀ s q G χ X).Asks ans (WrittenImprovementCalls p Θ D) := by
  unfold writtenImprovementTrial
  refine (Alg.Asks.inl draw).andThen fun S out => Alg.Asks.step_bind ?_
  have valid := writtenImprovementDraw_plane_input p Θ hp hΘ cells x e f s q G χ _ (Alg.out_inl.1 out)
  exact (Alg.Asks.ask valid).bind fun _ _ => Alg.Asks.step

variable {n r u δ g j p Θ D : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1700000 in
theorem writtenImprovementComplete_asks (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (bound : r*n ≤ D)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s a₀ : ℚ} (hs : 0 < s) (positive : 0 < Θ)
    (axisBudget : 2048*(p : ℝ)^2*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*(p : ℝ)^2*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun i => θ.equivFun.symm (χ (e.symm i))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (attempts : ℕ) (ans : AllowedAnswers (WrittenImprovementSig n)) :
    (writtenImprovementComplete hg attempts p Θ (writeCells A) x e f a₀ s q G χ).Asks ans
      (WrittenImprovementCalls p Θ D) := by
  have fromDraw := (writtenImprovementDraw_spec hz pres size realField x U hx v₀ hg hj bound e f q G χ
    hs positive axisBudget tailBudget quadric (fun a => ans (.inl a))).1.asks
  have ok (X : WrittenImprovementState n r) :=
    writtenImprovementTrial_asks p Θ (Fact.out : p.Prime).pos positive (writeCells A) x e f a₀ s q G χ X
      ans fromDraw
  unfold writtenImprovementComplete writtenImprovementSearch periodBoundedRankDescent
  refine (Alg.Asks.loop_forall fun Y => ?_).andThen fun _ _ => Alg.Asks.step
  unfold periodBoundedRankBody
  have advance := (ok Y).andThen (k := fun o =>
    Alg.step [] (writtenImprovementAdvance (hg := hg) p Θ (writeCells A) e
      (writtenWeylLattice (periodMultiplicationTable p (readPeriodCells n (writeCells A))) x
        ((2*j) • ω δ g) e).2 s (periodQuadricMass Θ s) Y o)) fun _ _ => Alg.Asks.step
  exact (advance.tries (N := attempts)).bind fun _ _ => Alg.Asks.pure

end PrimeFiltration.OneField
