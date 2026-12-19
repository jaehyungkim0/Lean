import PrimeFiltration.PeriodSquareProgram
import QL.Text.Alg.Cost.Rounds

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix
open scoped ENNReal

theorem writtenLatticeRoundingAlg_events {n r D k : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ)
    (a G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (c : Fin r → Fin n → ℚ)
    (L : Fin k → Fin k → Fin r → ℚ) (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ))
    (laws : Laws SamplingAndCoins) :
    (writtenLatticeRoundingAlg p T E a G c L cap).events laws ≤ 1 := by
  unfold Alg.events writtenLatticeRoundingAlg sample
  have main := Alg.wp_bind_le (r := 1) (r' := 0) (laws.good 1)
    (Alg.events_ask laws (.inl (writtenLatticeRoundingQuery p T E a G c)))
    (k := fun y => Alg.step [] (writtenLatticeRoundingOutput T E L cap c y))
    (fun _ _ => le_rfl)
  simpa only [add_zero] using! main

theorem filteredRoundingLoop_events {α : Type} {τ : α → Type} [Enc (∀ b, τ b)] [DecidableEq α]
    (trial : (a : α) → (∀ b, τ b) → Alg SamplingAndCoins (Option (τ a)))
    (l : List α) (start : ∀ a, τ a) (laws : Laws SamplingAndCoins)
    (calls : ∀ a χ, (trial a χ).events laws ≤ 1) :
    (filteredRoundingLoop trial l start).events laws ≤ 1 + l.length * (1 + ((l.length + 2 : ℕ) * 2 + 1)) := by
  unfold filteredRoundingLoop
  refine Alg.wp_forEach_le (laws.good 1) (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) ?_
  intro _ a _ state _ _
  cases state with
  | none => simp [filteredRoundingRound]
  | some χ =>
    rw [filteredRoundingRound, Alg.wp_bind]
    simp only [Alg.wp_step, Pi.zero_apply]
    change (Alg.tries (l.length + 2) (trial a χ)).events laws ≤ _
    simpa only [one_add_one_eq_two] using Alg.wp_tries (N := l.length + 2) (calls a χ)

theorem writtenSquare_events [Part3.Apps] [Pow2Rule] {n δ r : ℕ} {ν : Shape δ} {s : Path ν ν → ℕ}
    (p : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape) (G : WrittenSquareMajorants n s)
    (scale : Path ν ν → ℚ) (laws : Laws SamplingAndCoins) :
    let m := Fintype.card (Path ν ν)
    (writtenSquare p cells x e f G scale).events laws ≤ 1 + m * (1 + ((m + 2 : ℕ) * 2 + 1)) := by
  intro m
  unfold Alg.events writtenSquare Alg.andThen
  dsimp only [Alg.wp_bind]
  refine (Alg.wp_mono (laws.good 1) (g := 0) (fun o _ => by cases o <;> rfl)).trans ?_
  let ρ := writtenSquareTolerances p n ν scale
  let H := writtenWeylMetric (periodMultiplicationTable p (readPeriodCells n cells)) x.2 ν e
  let X := (nearX (∑ a, ρ a) / 2 : ℚ) • H
  let l := (Finset.univ : Finset (Path ν ν)).sort (· ≤ ·)
  have localCost (a : Path ν ν) (χ : WrittenSquareFunctionals n s) :
      (writtenSquareTrial p cells x e f X G ρ a χ).events laws ≤ 1 := by
    unfold writtenSquareTrial
    apply writtenLatticeRoundingAlg_events
  have output := filteredRoundingLoop_events (writtenSquareTrial p cells x e f X G ρ)
    l (0 : WrittenSquareFunctionals n s) laws localCost
  simpa only [Finset.length_sort, Finset.card_univ, m, l] using! output

theorem events_retry_half {S : Interface} {α : Type} {t : Alg S (Option α)}
    {L : Laws S} {C : ℝ≥0∞} (cost : t.events L ≤ C) (failure : t.prob L (· = none) ≤ 2⁻¹) :
    t.retry.events L ≤ 2 * (1 + C) := by
  refine (Alg.wp_retry_le_of_prob (y := 0) cost failure ?_ fun _ _ => le_rfl).trans_eq (add_zero _)
  rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, ← two_mul]

end PrimeFiltration.OneField
