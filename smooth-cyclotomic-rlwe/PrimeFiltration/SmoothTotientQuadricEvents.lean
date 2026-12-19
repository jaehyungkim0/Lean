import PrimeFiltration.SmoothTotientTableauEvents
import PrimeFiltration.PeriodQuadricEvents
import PrimeFiltration.SmoothTotientImprovementSearchEvents
import PrimeFiltration.SmoothTotientQuadric
import PrimeFiltration.SmoothTotientImprovementRound

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square Matrix Module OneField
open scoped ENNReal

variable {n r u δ g j : ℕ} {hg : g ∈ Set.Ioo 0 δ}
  {s : AlphaEven hg (2*j) → ℕ} [Part3.Apps] [Pow2Rule]

theorem smoothQuadric_events (p Θ : ℕ) [NeZero p] {N : ℕ} (D : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (a G : WrittenCovariance (n := n) (r := r)) (m : ℚ)
    (pieces : WrittenTableauMajorants n s) (scales : AlphaEven hg (2*j) → ℚ)
    (laws : Laws SamplingAndCoins) :
    (smoothQuadric p Θ D T one x e f part a G m pieces scales).events laws ≤ periodQuadricEventBound hg j r := by
  let I := periodQuadricCenterScale Θ m
  let lam := periodQuadricLevel Θ m
  let ρ := writtenQuadricTolerances (n*p) n hg j scales
  let B := tableWrittenWeylMetric T one x.2 (j • ω δ g) f
  let F := smoothQuadricFlagFunctional p T one x e f I a G
  have flagCost : F.events laws ≤ 1 := by
    unfold F smoothQuadricFlagFunctional
    apply smoothLatticeRoundingAlg_events
  have go : (Alg.tries 3 F).events laws ≤ 7 := by
    have h := Alg.wp_tries (N := 3) flagCost
    norm_num at h ⊢
    exact h
  have roundCost (χ : Fin r → Fin n → ℚ) :
      let forms := writtenQuadricForms T B e f I χ
      let low := smoothTableauRoundingLoop p T one x e part (writtenQuadricLowSet hg j)
        (lam • (forms.1 - forms.2)) pieces ρ
      let after η := by
        let d := writtenQuadricLowData e part lam forms.1 forms.2 η
        exact (Alg.tries 3 (smoothTableauLowRank p D T one x e f part lam d.1 d.2.1 d.2.2 pieces ρ)).bind
          fun o => Alg.step [] (o.map fun output => (χ, output))
      (low.andThen after).events laws ≤
        periodRoundingEventBound (writtenQuadricLowSet hg j).card +
          (periodTripleEventBound (periodTripleEventBound
            (periodHistoryEventBound (tableauRoundCount r (cLow δ)) +
              periodRoundingEventBound (writtenTableauHighSet hg j).card)) : ℕ) := by
    intro forms low after
    have lowCost : low.events laws ≤ periodRoundingEventBound (writtenQuadricLowSet hg j).card :=
      smoothTableauRoundingLoop_events p T one x e part laws _ _ _ _
    refine events_andThen_le lowCost fun η _ => ?_
    let d := writtenQuadricLowData e part lam forms.1 forms.2 η
    have b := smoothTableauLowRank_events p D T one x e f part laws lam d.1 d.2.1 d.2.2 pieces ρ
    have q := Alg.wp_tries (N := 3) b
    have withResult := Alg.wp_bind_le (r' := 0) (laws.good 1) q
      (k := fun o => Alg.step [] (o.map fun output => (χ, output))) (fun _ _ => le_rfl)
    simpa only [add_zero, periodTripleEventBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      using! withResult
  have all := events_andThen_le go (fun χ _ => roundCost χ)
  simpa only [periodQuadricEventBound, Nat.cast_add, Nat.cast_ofNat, add_assoc] using! all

theorem smoothImprovementComplete_events (attempts p Θ : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ scale : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (laws : Laws (writtenPlaneSig n)) :
    (smoothImprovementComplete hg attempts p Θ T one x e f a₀ scale q G χ).events (gauss.add laws) ≤
      (r*n + 1 : ℕ) * (1 + (attempts * 3 + 1)) := by
  let W := tableWrittenWeylLattice T one x ((2*j) • ω δ g) e
  let X := writtenLatticeCarrier W
  have rk : finrank ℤ X ≤ r*n := (finrank_le_qdim X).trans_eq (by
    change Enumeration.card (Fin r) * (Enumeration.card (Fin n) * 1) = _
    simp)
  unfold smoothImprovementComplete
  have h := events_andThen_le (smoothImprovementSearch_events (hg := hg) p Θ T one x e f a₀ scale
    (periodQuadricMass Θ scale) W.2 q G χ X laws attempts) (b := 0)
    (k := fun z => Alg.step [] (some (z.map id (tableImprovementFlag hg T x e)))) (fun _ _ => le_rfl)
  rw [add_zero] at h
  refine h.trans ?_
  push_cast
  gcongr
  exact_mod_cast rk

theorem smoothImprovementRound_events (p Θ : ℕ) [NeZero p] {N : ℕ} (D : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu) (a₀ scale : ℚ)
    (a G : WrittenCovariance (n := n) (r := r))
    (pieces : WrittenTableauMajorants n s) (scales : AlphaEven hg (2*j) → ℚ)
    (laws : Laws (writtenPlaneSig n)) :
    (smoothImprovementRound p Θ D T one x e f part a₀ scale a G pieces scales).events (gauss.add laws) ≤
      periodTripleEventBound (periodQuadricEventBound hg j r) +
        (r*n+1 : ℕ) * (1 + (periodImprovementAttempts r n * 3 + 1)) := by
  let L := gauss.add laws
  let Q := smoothQuadric p Θ D T one x e f part a G scale pieces scales
  have base : (Alg.tries 3 Q).inl.events L ≤ (periodTripleEventBound (periodQuadricEventBound hg j r) : ℕ) := by
    unfold Alg.events
    rw [Alg.wp_inl]
    have t := Alg.wp_tries (N := 3) (smoothQuadric_events p Θ D T one x e f part a G scale pieces scales gauss)
    simpa only [periodTripleEventBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using! t
  exact events_andThen_le base fun res _ =>
    smoothImprovementComplete_events (periodImprovementAttempts r n) p Θ T one x e f a₀ scale res.2.1 res.2.2 res.1 laws

end PrimeFiltration
