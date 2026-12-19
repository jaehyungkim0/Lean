import PrimeFiltration.PeriodSchedulerDeterminantTable
import QL.Text.Alg.Cost.Rounds

namespace PrimeFiltration.RankOne

open QL QL.P01 Matrix
open scoped ENNReal

/-- One scalar-root trial asks the Gaussian oracle once. -/
theorem periodRootPowerAlg_events {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (x : WrittenLattice n 1) (k : ℕ)
    (state : (Fin n → ℚ) × ℚ) (laws : Laws SamplingAndCoins) :
    (periodRootPowerAlg p T D x k state).events laws ≤ 1 := by
  let d := periodRootPowerData T D x k
  let q := periodRootQuery p T d.2 d.1 state.1 state.2
  have h := Alg.wp_bind_le (r := 1) (r' := 0) (laws.good 1) (Alg.events_ask laws (.inl q))
    (k := fun y => Alg.step [] (periodRootOutput p T d.2 d.1 state.2 y)) (fun _ _ => le_rfl)
  rw [add_zero] at h
  exact h

theorem periodRankOneChain_events {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (x : WrittenLattice n 1) (J : ℕ)
    (seed : (Fin n → ℚ) × ℚ) (laws : Laws SamplingAndCoins) :
    (periodRankOneChain p T D x J seed).events laws ≤ 1 + J * (1 + ((J+1 : ℕ) * 2 + 1)) := by
  unfold periodRankOneChain
  have h := Alg.wp_forEach_le (laws.good 1) (l := List.range J)
    (s := some seed) (k := fun j state => state.elim (pure none) fun a =>
      Alg.tries (J+1) (periodRootPowerAlg p T D x (2^(J-(j+1))) a))
    (T := (J+1 : ℕ) * 2 + 1) (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    (by
      intro _ j _ state _ _
      cases state with
      | none => simp
      | some a =>
        simpa only [Option.elim_some, one_add_one_eq_two] using
          Alg.wp_tries (N := J+1) (periodRootPowerAlg_events p T D x (2^(J-(j+1))) a laws))
  simpa only [List.length_range] using! h

theorem writtenDeterminantPowerDescent_events {n δ : ℕ} (p : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (V : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (x : WrittenLattice (n+1) δ)
    (k : ℕ) (laws : Laws SamplingAndCoins) :
    let J := periodSeedDepth p (n+1)
    (writtenDeterminantPowerDescent p T V x k).events laws ≤ 1 + J * (1 + ((J+1 : ℕ) * 2 + 1)) :=
  periodRankOneChain_events p T V _ _ _ laws

end PrimeFiltration.RankOne

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix RankOne
open scoped ENNReal

theorem periodDeterminantCalls_events {n δ : ℕ} (p D : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (V : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (x : WrittenLattice (n+1) δ)
    (laws : Laws SamplingAndCoins) :
    let J := periodSeedDepth p (n+1)
    let B : ℝ≥0∞ := 1 + J * (1 + ((J+1 : ℕ) * 2 + 1))
    (periodDeterminantCalls p D T V x).events laws ≤ 1 + D * (1 + (((D+1).size+3 : ℕ) * (B+1) + 1)) := by
  intro J B
  let l := List.range' 1 D
  let t k := Alg.tries ((D+1).size+3) (writtenDeterminantPowerDescent p T V x k)
  let go k (acc : List ((Fin (n+1) → ℚ) × ℚ)) :
      Alg SamplingAndCoins (List ((Fin (n+1) → ℚ) × ℚ) ⊕ Unit) :=
    (t k).bind fun o => pure (o.elim (.inr ()) fun y => .inl (acc ++ [y]))
  let c : ℝ≥0∞ := ((D+1).size+3 : ℕ) * (B+1) + 1
  have bound k s : (go k s).events laws ≤ c := by
    have f : (t k).events laws ≤ c := Alg.wp_tries (writtenDeterminantPowerDescent_events p T V x k laws)
    have h := Alg.wp_bind_le (r' := 0) (laws.good 1) f
      (k := fun o => pure (o.elim (Sum.inr ()) fun y => Sum.inl (s ++ [y]))) (fun _ _ => le_rfl)
    rw [add_zero] at h
    exact h
  have steps : (Alg.forEachUntil l [] go).events laws ≤ 1 + D * (1+c) := by
    simpa only [l,List.length_range'] using! Alg.wp_forEachUntil_le (laws.good 1)
      (l := l) (s := []) (k := go) (T := c) (fun _ _ => True) trivial
      (fun _ _ _ _ _ _ _ _ => trivial) (fun _ k _ s _ _ => bound k s)
  have main := Alg.wp_bind_le (r' := 0) (laws.good 1) steps
    (k := fun y => pure y.getLeft?) (fun _ _ => le_rfl)
  rw [add_zero] at main
  exact main

end PrimeFiltration.OneField
