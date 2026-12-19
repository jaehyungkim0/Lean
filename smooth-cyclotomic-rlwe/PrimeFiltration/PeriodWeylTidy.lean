import PrimeFiltration.PeriodDyadicShapeKit
import PrimeFiltration.PeriodSquareProgram
import QL.P01.Counts.Elementary.Normal

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField

/-- A retained form has a short odd scale factor and either the exact
scaled reference metric or a comparison matrix reset on a controlled grid. -/
structure WrittenWeylTidy {n r : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (H : WrittenCovariance (n := n) (r := r)) (c : WrittenNormalizedMajorant n r) : Prop where
  dyadic : Dyadic (8*r) c.2.2
  comparison : c.2.1 = c.2.2 • H ∨ ∃ s : ℚ, 0 < s ∧ c.2.2 ≤ 8*s ∧
    ∀ i j k, (c.2.1 i j k).den ≤ 3*periodNormalizeGrid p T H s

abbrev PeriodSchedulerTrim {n δ : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (ν : Shape δ) (c : WrittenNormalizedMajorant n (writtenShapeRank ν)) :=
  WrittenWeylTidy p T (writtenWeylMetric T x.2 ν (Enumeration.equiv (SST ν))) c

theorem writtenWeylDyadicNormalize_tidy {n δ : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n δ) (ν : Shape δ) (c : WrittenNormalizedMajorant n (writtenShapeRank ν))
    (hs : 0 < c.2.2) :
    let H := writtenWeylMetric T x.2 ν (Enumeration.equiv (SST ν))
    WrittenWeylTidy p T H (writtenWeylDyadicNormalize p T x ν c) := by
  intro H
  have rpos : 0 < writtenShapeRank ν := by
    rw [writtenShapeRank, Enumeration.card_eq]
    exact Fintype.card_pos
  have h := periodDyadicAbove_bounds (mul_pos four_pos hs)
  refine ⟨⟨1, Int.clog 2 (4*c.2.2), by change 1 ≤ 8 * writtenShapeRank ν; omega,
    by simp [writtenWeylDyadicNormalize, writtenImprovementNormalize,
    periodDyadicAbove]⟩, .inr ⟨c.2.2, hs, ?_, ?_⟩⟩
  · change periodDyadicAbove (4*c.2.2) ≤ 8*c.2.2
    linarith only [h.2]
  · intro i j k
    exact resetMetric_den_le (by unfold periodNormalizeGrid; positivity) c.2.2 c.2.1 H i j k

theorem writtenSquare_tidy [Part3.Apps] [Pow2Rule] {n δ : ℕ} {ν : Shape δ}
    (p : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (children : (a : Path ν ν) → WrittenNormalizedMajorant n (writtenShapeRank a.shape))
    (answers : AllowedAnswers SamplingAndCoins) :
    let T := periodMultiplicationTable p (readPeriodCells n cells)
    let e := Enumeration.equiv (SST ν)
    let H := writtenWeylMetric T x.2 ν e
    let run := writtenSquare p cells x e (fun a => Enumeration.equiv (SST a.shape))
      (fun a => ((children a).1, (children a).2.1)) (fun a => (children a).2.2)
    ∀ c, run.Out answers (some c) → WrittenWeylTidy p T H c := by
  intro T e H run c out
  unfold run writtenSquare at out
  obtain ⟨χ, -, eq⟩ := Alg.out_andThen.1 out
  have same := Option.some.inj (Alg.out_step.1 eq)
  subst c
  let ρ := writtenSquareTolerances p n ν (fun a => (children a).2.2)
  let N := (∑ a, ρ a : ℚ)
  let r := writtenShapeRank ν
  have pow : ∃ z : ℤ, nearX N = (2 : ℚ)^z := by
    unfold nearX simeq
    exact ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := pow
  refine ⟨⟨5*r, z-2, by change 5*r ≤ 8*r; omega, ?_⟩, .inl rfl⟩
  change 5/4 * nearX N * (r : ℚ) = ((5*r : ℕ) : ℚ) * 2 ^ (z-2)
  rw [hz, zpow_sub₀ two_ne_zero]
  push_cast
  ring

end PrimeFiltration.OneField
