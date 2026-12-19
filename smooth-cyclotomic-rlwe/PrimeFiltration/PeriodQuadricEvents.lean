import PrimeFiltration.PeriodTableauEvents
import PrimeFiltration.PeriodQuadricProgram
import PrimeFiltration.PeriodImprovementRound

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix Module
open scoped ENNReal

/-- A three-attempt block pays for each attempt and for the loop ticks. -/
def periodTripleEventBound (m : ℕ) : ℕ := 3*(m+1)+1

noncomputable def periodQuadricEventBound {δ g : ℕ} (hg : g ∈ Set.Ioo 0 δ) (j r : ℕ) : ℕ :=
  7 + periodRoundingEventBound (writtenQuadricLowSet hg j).card +
    periodTripleEventBound (periodTripleEventBound
      (periodHistoryEventBound (tableauRoundCount r (cLow δ)) +
        periodRoundingEventBound (writtenTableauHighSet hg j).card))

variable {n r u δ g j : ℕ} {hg : g ∈ Set.Ioo 0 δ}
  {s : AlphaEven hg (2*j) → ℕ} [Part3.Apps] [Pow2Rule]

theorem writtenQuadric_events (p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (a G : WrittenCovariance (n := n) (r := r)) (m : ℚ)
    (pieces : WrittenTableauMajorants n s) (scales : AlphaEven hg (2*j) → ℚ)
    (laws : Laws SamplingAndCoins) :
    (writtenQuadric p Θ cells x e f part a G m pieces scales).events laws ≤ periodQuadricEventBound hg j r := by
  let I := periodQuadricCenterScale Θ m
  let lam := periodQuadricLevel Θ m
  let ρ := writtenQuadricTolerances p n hg j scales
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let B := writtenWeylMetric T x.2 (j • ω δ g) f
  let F := writtenQuadricFlagFunctional p cells x e f I a G
  have flagCost : F.events laws ≤ 1 := by
    unfold F writtenQuadricFlagFunctional
    apply writtenLatticeRoundingAlg_events
  have go : (Alg.tries 3 F).events laws ≤ 7 := by
    have h := Alg.wp_tries (N := 3) flagCost
    norm_num at h ⊢
    exact h
  have roundCost (χ : Fin r → Fin n → ℚ) :
      let forms := writtenQuadricForms T B e f I χ
      let low := writtenTableauRoundingLoop p cells x e part (writtenQuadricLowSet hg j)
        (lam • (forms.1 - forms.2)) pieces ρ
      let after η := by
        let d := writtenQuadricLowData e part lam forms.1 forms.2 η
        exact (Alg.tries 3 (writtenTableauLowRank p cells x e f part lam d.1 d.2.1 d.2.2 pieces ρ)).bind
          fun o => Alg.step [] (o.map fun output => (χ, output))
      (low.andThen after).events laws ≤
        periodRoundingEventBound (writtenQuadricLowSet hg j).card +
          (periodTripleEventBound (periodTripleEventBound
            (periodHistoryEventBound (tableauRoundCount r (cLow δ)) +
              periodRoundingEventBound (writtenTableauHighSet hg j).card)) : ℕ) := by
    intro forms low after
    have lowCost : low.events laws ≤ periodRoundingEventBound (writtenQuadricLowSet hg j).card :=
      writtenTableauRoundingLoop_events p cells x e part laws _ _ _ _
    refine events_andThen_le lowCost fun η _ => ?_
    let d := writtenQuadricLowData e part lam forms.1 forms.2 η
    have b := writtenTableauLowRank_events p cells x e f part laws lam d.1 d.2.1 d.2.2 pieces ρ
    have q := Alg.wp_tries (N := 3) b
    have withResult := Alg.wp_bind_le (r' := 0) (laws.good 1) q
      (k := fun o => Alg.step [] (o.map fun output => (χ, output))) (fun _ _ => le_rfl)
    simpa only [add_zero, periodTripleEventBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      using! withResult
  have all := events_andThen_le go (fun χ _ => roundCost χ)
  simpa only [periodQuadricEventBound, Nat.cast_add, Nat.cast_ofNat, add_assoc] using! all

theorem writtenImprovementComplete_events (attempts p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ scale : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (laws : Laws (writtenPlaneSig n)) :
    (writtenImprovementComplete hg attempts p Θ cells x e f a₀ scale q G χ).events (gauss.add laws) ≤
      (r*n + 1 : ℕ) * (1 + (attempts * 3 + 1)) := by
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let W := writtenWeylLattice T x ((2*j) • ω δ g) e
  let X := writtenLatticeCarrier W
  have rk : finrank ℤ X ≤ r*n := (finrank_le_qdim X).trans_eq (by
    change Enumeration.card (Fin r) * (Enumeration.card (Fin n) * 1) = _
    simp)
  unfold writtenImprovementComplete
  have h := events_andThen_le (writtenImprovementSearch_events (hg := hg) p Θ cells x e f a₀ scale
    (periodQuadricMass Θ scale) W.2 q G χ X laws attempts) (b := 0)
    (k := fun z => Alg.step [] (some (z.map id (writtenImprovementFlag hg T x e)))) (fun _ _ => le_rfl)
  rw [add_zero] at h
  refine h.trans ?_
  push_cast
  gcongr
  exact_mod_cast rk

theorem writtenImprovementRound_events (p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu) (a₀ scale : ℚ)
    (a G : WrittenCovariance (n := n) (r := r))
    (pieces : WrittenTableauMajorants n s) (scales : AlphaEven hg (2*j) → ℚ)
    (laws : Laws (writtenPlaneSig n)) :
    (writtenImprovementRound p Θ cells x e f part a₀ scale a G pieces scales).events (gauss.add laws) ≤
      periodTripleEventBound (periodQuadricEventBound hg j r) +
        (r*n+1 : ℕ) * (1 + (periodImprovementAttempts r n * 3 + 1)) := by
  let L := gauss.add laws
  let Q := writtenQuadric p Θ cells x e f part a G scale pieces scales
  have base : (Alg.tries 3 Q).inl.events L ≤ (periodTripleEventBound (periodQuadricEventBound hg j r) : ℕ) := by
    unfold Alg.events
    rw [Alg.wp_inl]
    have t := Alg.wp_tries (N := 3) (writtenQuadric_events p Θ cells x e f part a G scale pieces scales gauss)
    simpa only [periodTripleEventBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using! t
  exact events_andThen_le base fun res _ =>
    writtenImprovementComplete_events (periodImprovementAttempts r n) p Θ cells x e f a₀ scale res.2.1 res.2.2 res.1 laws

end PrimeFiltration.OneField
