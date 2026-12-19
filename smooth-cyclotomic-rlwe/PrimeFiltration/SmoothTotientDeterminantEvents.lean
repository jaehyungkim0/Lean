import PrimeFiltration.SmoothTotientSchedulerDeterminantTable
import QL.Text.Alg.Cost.Rounds

namespace PrimeFiltration

open QL QL.P01 Matrix OneField RankOne
open scoped ENNReal

/-- One scalar-root trial asks the Gaussian oracle once. -/
theorem smoothRootPowerAlg_events {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n 1) (k : ℕ)
    (state : (Fin n → ℚ) × ℚ) (laws : Laws SamplingAndCoins) :
    (smoothRootPowerAlg p T one x k state).events laws ≤ 1 := by
  let d := tableRootPowerData T one x k
  let q := smoothRootQuery p T d.2 d.1 state.1 state.2
  have h := Alg.wp_bind_le (r := 1) (r' := 0) (laws.good 1) (Alg.events_ask laws (.inl q))
    (k := fun y => Alg.step [] (smoothRootOutput p T d.2 d.1 state.2 y)) (fun _ _ => le_rfl)
  rw [add_zero] at h
  exact h

theorem smoothRankOneChain_events {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n 1) (J : ℕ)
    (seed : (Fin n → ℚ) × ℚ) (laws : Laws SamplingAndCoins) :
    (smoothRankOneChain p T one x J seed).events laws ≤ 1 + J * (1 + ((J+1 : ℕ) * 2 + 1)) := by
  unfold smoothRankOneChain
  have h := Alg.wp_forEach_le (laws.good 1) (l := List.range J)
    (s := some seed) (k := fun j state => state.elim (pure none) fun a =>
      Alg.tries (J+1) (smoothRootPowerAlg p T one x (2^(J-(j+1))) a))
    (T := (J+1 : ℕ) * 2 + 1) (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    (by
      intro _ j _ state _ _
      cases state with
      | none => simp
      | some a =>
        simpa only [Option.elim_some, one_add_one_eq_two] using
          Alg.wp_tries (N := J+1) (smoothRootPowerAlg_events p T one x (2^(J-(j+1))) a laws))
  simpa only [List.length_range] using! h

theorem smoothDeterminantDescent_events {n δ : ℕ} (p : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (one : Fin (n+1) → ℚ) (x : WrittenLattice (n+1) δ)
    (k : ℕ) (laws : Laws SamplingAndCoins) :
    let J := periodSeedDepth p (n+1)
    (smoothDeterminantDescent p T one x k).events laws ≤ 1 + J * (1 + ((J+1 : ℕ) * 2 + 1)) :=
  smoothRankOneChain_events p T one _ _ _ laws

end PrimeFiltration

namespace PrimeFiltration

open QL QL.P01 Matrix OneField RankOne
open scoped ENNReal

theorem smoothDeterminantCalls_events {n δ : ℕ} (p D : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (one : Fin (n+1) → ℚ) (x : WrittenLattice (n+1) δ)
    (laws : Laws SamplingAndCoins) :
    let J := periodSeedDepth p (n+1)
    let B : ℝ≥0∞ := 1 + J * (1 + ((J+1 : ℕ) * 2 + 1))
    (smoothDeterminantCalls p D T one x).events laws ≤ 1 + D * (1 + (((D+1).size+3 : ℕ) * (B+1) + 1)) := by
  intro J B
  let l := List.range' 1 D
  let t k := Alg.tries ((D+1).size+3) (smoothDeterminantDescent p T one x k)
  let go k (acc : List ((Fin (n+1) → ℚ) × ℚ)) :
      Alg SamplingAndCoins (List ((Fin (n+1) → ℚ) × ℚ) ⊕ Unit) :=
    (t k).bind fun o => pure (o.elim (.inr ()) fun y => .inl (acc ++ [y]))
  let c : ℝ≥0∞ := ((D+1).size+3 : ℕ) * (B+1) + 1
  have bound k s : (go k s).events laws ≤ c := by
    have f : (t k).events laws ≤ c := Alg.wp_tries (smoothDeterminantDescent_events p T one x k laws)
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

end PrimeFiltration
