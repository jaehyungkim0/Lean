import PrimeFiltration.SmoothTotientSquare
import PrimeFiltration.PeriodSquareEvents
import QL.Text.Alg.Cost.Rounds

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square Matrix OneField
open scoped ENNReal

theorem smoothLatticeRoundingAlg_events {n r D k : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ)
    (a G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (c : Fin r → Fin n → ℚ)
    (L : Fin k → Fin k → Fin r → ℚ) (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ))
    (laws : Laws SamplingAndCoins) :
    (smoothLatticeRoundingAlg p T E a G c L cap).events laws ≤ 1 := by
  unfold Alg.events smoothLatticeRoundingAlg sample
  have main := Alg.wp_bind_le (r := 1) (r' := 0) (laws.good 1)
    (Alg.events_ask laws (.inl (smoothLatticeRoundingQuery p T E a G c)))
    (k := fun y => Alg.step [] (smoothLatticeRoundingOutput T E L cap c y))
    (fun _ _ => le_rfl)
  simpa only [add_zero] using! main

theorem smoothSquare_events [Part3.Apps] [Pow2Rule] {n δ r : ℕ} {ν : Shape δ} {s : Path ν ν → ℕ}
    (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape) (G : WrittenSquareMajorants n s)
    (scale : Path ν ν → ℚ) (laws : Laws SamplingAndCoins) :
    let m := Fintype.card (Path ν ν)
    (smoothSquare p table one x e f G scale).events laws ≤ 1 + m * (1 + ((m + 2 : ℕ) * 2 + 1)) := by
  intro m
  unfold Alg.events smoothSquare Alg.andThen
  dsimp only [Alg.wp_bind]
  refine (Alg.wp_mono (laws.good 1) (g := 0) (fun o _ => by cases o <;> rfl)).trans ?_
  let ρ := writtenSquareTolerances (n*p) n ν scale
  let H := tableWrittenWeylMetric table one x.2 ν e
  let X := (nearX (∑ a, ρ a) / 2 : ℚ) • H
  let l := (Finset.univ : Finset (Path ν ν)).sort (· ≤ ·)
  have localCost (a : Path ν ν) (χ : WrittenSquareFunctionals n s) :
      (smoothSquareTrial p table one x e f X G ρ a χ).events laws ≤ 1 := by
    unfold smoothSquareTrial
    apply smoothLatticeRoundingAlg_events
  have output := filteredRoundingLoop_events (smoothSquareTrial p table one x e f X G ρ)
    l (0 : WrittenSquareFunctionals n s) laws localCost
  simpa only [Finset.length_sort, Finset.card_univ, m, l] using! output

end PrimeFiltration
