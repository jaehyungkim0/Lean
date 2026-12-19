import PrimeFiltration.SmoothTotientTableauLowRank
import PrimeFiltration.PeriodTableauEvents
import PrimeFiltration.SmoothTotientSquareEvents
import PrimeFiltration.PeriodImprovementSearchEvents

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square Matrix OneField
open scoped ENNReal

variable {n r u δ g j : ℕ} {hg : g ∈ Set.Ioo 0 δ}
  {s : AlphaEven hg (2*j) → ℕ} (p : ℕ) [NeZero p] {N : ℕ} (D : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
  (e : Fin r ≃ SST ((2*j) • ω δ g)) (half : Fin u ≃ SST (j • ω δ g))
  (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
  (laws : Laws SamplingAndCoins)

omit hg in
theorem smoothTableauCoinTrial_events (valid : g ∈ Set.Ioo 0 δ) (b : ℚ) (B : WrittenCovariance (n := n) (r := r)) :
    (smoothTableauCoinTrial (m := p) b D T one x valid e half B).events laws ≤ 1 := by
  unfold smoothTableauCoinTrial smoothSketchCoinTrial
  exact (Alg.wp_bind_le (r' := 0) (laws.good 1) (Alg.events_ask laws (.inr _))
    (fun _ _ => le_rfl)).trans_eq (add_zero _)

omit hg in
theorem smoothTableauHistoryLoop_events (valid : g ∈ Set.Ioo 0 δ) (b : ℚ)
    (K₁ : WrittenCovariance (n := n) (r := r)) (rounds : ℕ) :
    (smoothTableauHistoryLoop p b D T one x valid e half K₁ rounds).events laws ≤ periodHistoryEventBound rounds := by
  unfold smoothTableauHistoryLoop
  have base := Alg.wp_forEach_le (laws.good 1) (l := List.range rounds)
    (s := some []) (k := fun _ => smoothTableauHistoryRound p b D T one x valid e half K₁ (rounds+1))
    (T := (rounds+1 : ℕ) * 2 + 1) (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    (by
      intro _ a _ state _ _
      cases state with
      | none => simp [smoothTableauHistoryRound]
      | some history =>
        let B := nextTableauCovariance (rationalTableauProject valid e) K₁ history
        have t := Alg.wp_tries (N := rounds+1) (smoothTableauCoinTrial_events p D T one x e half laws valid b B)
        have h := Alg.wp_bind_le (r' := 0) (laws.good 1) t
          (k := fun ret => Alg.step [] (ret.map fun D => history ++ [D])) (fun _ _ => le_rfl)
        rw [add_zero, one_add_one_eq_two] at h
        exact h)
  simpa only [List.length_range, periodHistoryEventBound, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat] using! base

omit [NeZero p] in
theorem smoothTableauRoundingLoop_events (B : Finset (AlphaEven hg (2*j)))
    (X : WrittenCovariance (n := n) (r := r)) (G : WrittenTableauMajorants n s)
    (ρ : AlphaEven hg (2*j) → ℚ) :
    (smoothTableauRoundingLoop p T one x e f B X G ρ).events laws ≤ periodRoundingEventBound B.card := by
  have attemptCost (a : AlphaEven hg (2*j)) (χ : WrittenTableauFunctionals n s) :
      (smoothTableauRoundingTrial p T one x e f B X G ρ a χ).events laws ≤ 1 := by
    unfold smoothTableauRoundingTrial
    apply smoothLatticeRoundingAlg_events
  have main := filteredRoundingLoop_events (smoothTableauRoundingTrial p T one x e f B X G ρ)
    B.sort (0 : WrittenTableauFunctionals n s) laws attemptCost
  simpa only [smoothTableauRoundingLoop, Finset.length_sort, periodRoundingEventBound, Nat.cast_add,
    Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using! main

omit [NeZero p] in
theorem smoothTableauTerminalAlg_events (batch : ℕ) (lam₀ : ℚ)
    (A Ψ K : WrittenCovariance (n := n) (r := r)) (history : WrittenCovarianceHistory n r)
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    (smoothTableauTerminalAlg p batch T one x e f lam₀ A Ψ K history G ρ).events laws ≤
      periodRoundingEventBound (writtenTableauHighSet hg j).card := by
  let H := tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e
  let P := rationalTableauProject hg e
  let B := writtenTableauHighSet hg j
  let X := writtenTableauTerminalTarget P lam₀ H A Ψ K history
  let Q := (recomputeTableauState P K history).2
  have h := Alg.wp_bind_le (r' := 0) (laws.good 1)
    (smoothTableauRoundingLoop_events p T one x e f laws B X G ρ)
    (k := fun o => Alg.step [] (o.map fun χ =>
      let integral := A + writtenTableauRounded e f B χ
      (integral, ((2 * (history.length * batch) : ℕ) : ℚ) • Q +
        ((2*r : ℕ) : ℚ) • (integral + Ψ - Q)))) (fun _ _ => le_rfl)
  rw [add_zero] at h
  exact h

theorem smoothTableauLowRank_events (lam : ℚ) (A Ψ K : WrittenCovariance (n := n) (r := r))
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    let h := periodHistoryEventBound (tableauRoundCount r (cLow δ))
    let b := periodRoundingEventBound (writtenTableauHighSet hg j).card
    (smoothTableauLowRank p D T one x e half f lam A Ψ K G ρ).events laws ≤ 3 * (h+b+1) + 1 := by
  intro h b
  let H := tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e
  let K₁ := writtenTableauShiftedForm lam H K
  let batch := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
  let R := tableauRoundCount r (cLow δ)
  have hist := smoothTableauHistoryLoop_events p D T one x e half laws hg (3*lam) K₁ R
  have trial := events_andThen_le hist
    (fun history _ => smoothTableauTerminalAlg_events p T one x e f laws batch (tableauShift lam r) A Ψ K₁ history G ρ)
  have bound := Alg.wp_tries (N := 3) trial
  simpa using! bound

end PrimeFiltration
