import SubexponentialFiltration.Reconstruction
import QL.Text.Alg.Loops.Attempts

namespace SubexponentialFiltration

open QL Alg
open scoped ENNReal

/-- Rational cutoff used by the value search. Exponentiation only occurs
on the polynomial index of a geometric grid. -/
def valueGrid (n j : ℕ) : ℚ := (1+1/(64*(n : ℚ)))^j

def valuePad (n : ℕ) (x : ℚ) : ℚ := x*(1+1/(32*(n : ℚ)))

/-- Use the first that returns a certificate and retain the padded cutoff.
The certificate itself is consumed by the checked trial. -/
noncomputable def planeValueGrid {S : Interface} {α : Type} (n J : ℕ)
    (trial : ℚ → Alg S (Option α)) : Alg S (Option ℚ) :=
  Alg.firstSome (List.range (J+1)) fun j =>
    (trial (valueGrid n j)).bind fun out =>
      Alg.step [] (out.map fun _ => valuePad n (valueGrid n j))

theorem valueGrid_pos (n j : ℕ) : 0 < valueGrid n j := by
  have : (0 : ℚ) ≤ 1/(64*(n : ℚ)) := by positivity
  exact pow_pos (by linarith) _

private theorem valueGrid_log (n j : ℕ) :
    Real.log (valueGrid n j : ℝ)/2 = j*(Real.log (1+1/(64*(n : ℝ)))/2) := by
  unfold valueGrid
  push_cast
  rw [Real.log_pow]
  ring

private theorem valueGrid_logStep {n : ℕ} (hn : 1 ≤ n) :
    let x := 1/(64*(n : ℝ))
    1/(256*(n : ℝ)) ≤ Real.log (1+x)/2 ∧ Real.log (1+x)/2 ≤ 1/(128*(n : ℝ)) := by
  intro x
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ x := by dsimp [x]; positivity
  have h1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_one (by positivity)]
    linarith
  have lo : x/2 ≤ Real.log (1+x) := calc
    _ ≤ 2*x/(x+2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]
    _ ≤ _ := Real.le_log_one_add_of_nonneg h0
  have hi : Real.log (1+x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1+x by positivity)
    linarith
  change 1/(256*(n : ℝ)) ≤ _ ∧ _ ≤ 1/(128*(n : ℝ))
  have loEq : 1/(256*(n : ℝ)) = x/4 := by dsimp [x]; ring
  have hiEq : 1/(128*(n : ℝ)) = x/2 := by dsimp [x]; ring
  rw [loEq,hiEq]
  constructor <;> linarith only [lo,hi]

theorem valueGrid_covers {n J : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu : u ≤ (J : ℝ)/(256*n)) : u ≤ Real.log (valueGrid n J : ℝ)/2 := by
  rw [valueGrid_log]
  have le := mul_le_mul_of_nonneg_left (valueGrid_logStep hn).1 (Nat.cast_nonneg (α := ℝ) J)
  simpa only [mul_one_div] using hu.trans (by simpa only [mul_one_div] using le)

def CertifiedValue (n : ℕ) (u : ℝ) (q : ℚ) : Prop :=
  0 < q ∧ u ≤ Real.log (q : ℝ)/2 ∧ Real.log (q : ℝ)/2 ≤ u + 1/(32*n)

set_option maxHeartbeats 1200000 in
/-- The ordered search pays only the failure probability of the first grid
point at or above the true value. Earlier successful tests remain accurate
by the one-sided certificate, even when their hypotheses fail. -/
theorem planeValueGrid_spec {S : Interface} {α : Type} {L : Laws S}
    {n J : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 ≤ u) (bound : u ≤ (J : ℝ)/(256*n))
    (trial : ℚ → Alg S (Option α)) {ε : ℝ≥0∞}
    (sound : ∀ j < J+1, ∀ a, (trial (valueGrid n j)).Out L.ans (some a) →
      u ≤ Real.log (valueGrid n j : ℝ)/2 + 1/(128*n))
    (complete : ∀ j < J+1, u ≤ Real.log (valueGrid n j : ℝ)/2 →
      (trial (valueGrid n j)).prob L (· = none) ≤ ε) :
    let run := planeValueGrid n J trial
    run.Sure L.ans (fun out => ∀ q ∈ out, 0 < q ∧ u ≤ Real.log (q : ℝ)/2) ∧
    run.prob L (fun out => ¬ ∃ q ∈ out, CertifiedValue n u q) ≤ ε := by
  classical
  intro run
  let X := valueGrid n
  let pad j := valuePad n (X j)
  let f j := (trial (X j)).bind fun out => Alg.step [] (out.map fun _ => pad j)
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have pos (j : ℕ) : 0 < pad j := mul_pos (valueGrid_pos n j) (by
    have : (0 : ℚ) ≤ 1/(32*(n : ℚ)) := by positivity
    linarith)
  have accepted {j : ℕ} (hj : j < J+1) {q : ℚ}
      (out : (f j).Out L.ans (some q)) :
      q = pad j ∧ u ≤ Real.log (q : ℝ)/2 ∧
        (Real.log (X j : ℝ)/2 ≤ u + 1/(128*n) → CertifiedValue n u q) := by
    obtain ⟨opt,hopt,hstep⟩ := Alg.out_bind.mp out
    cases opt with
    | none => cases (Alg.out_step.mp hstep : some q = (none : Option ℚ))
    | some a =>
      have eq := (Option.some.inj (Alg.out_step.mp hstep)).symm
      have h := padded_degree_estimate nR (Rat.cast_pos.mpr (valueGrid_pos n j)) (sound j hj a hopt)
      subst q
      have eq : (pad j : ℝ) = (X j : ℝ)*(1+1/(32*(n : ℝ))) := by simp [pad,valuePad]
      refine ⟨rfl, by rw [eq]; exact h.1, fun close => ⟨pos j, ?_, ?_⟩⟩
      · rw [eq]; exact h.1
      · rw [eq]; exact h.2 close
  constructor
  · apply Alg.sure_firstSome
    intro j hj out ho q hq
    have got := accepted (List.mem_range.mp hj) (Option.mem_def.mp hq ▸ ho)
    exact ⟨got.1 ▸ pos j,got.2.1⟩
  · let P j := u ≤ Real.log (X j : ℝ)/2
    have someP : ∃ j, P j := ⟨J,valueGrid_covers hn bound⟩
    let k := Nat.find someP
    have hk : P k := Nat.find_spec someP
    have lk : k ≤ J := Nat.find_min' someP (valueGrid_covers hn bound)
    have below (j : ℕ) (hj : j < k) : ¬P j := Nat.find_min someP hj
    have closek : Real.log (X k : ℝ)/2 ≤ u + 1/(128*n) := by
      cases eq : k with
      | zero =>
        simp only [X,valueGrid,pow_zero,Rat.cast_one,Real.log_one,zero_div]
        exact add_nonneg hu (by positivity)
      | succ t =>
        have lt := lt_of_not_ge (below t (by omega))
        have same : Real.log (X k : ℝ)/2 =
            Real.log (X t : ℝ)/2 + Real.log (1+1/(64*(n : ℝ)))/2 := by
          dsimp [X]
          rw [eq,valueGrid_log,valueGrid_log,Nat.cast_succ]
          ring
        rw [eq] at same
        rw [same]
        exact add_le_add lt.le (valueGrid_logStep hn).2
    have split : ∃ v, List.range (J+1) = List.range k ++ k :: v := by
      refine ⟨(List.range' (k+1) (J-k)), ?_⟩
      calc
        List.range (J+1) = List.range' 0 (J+1) := List.range_eq_range' ..
        _ = List.range' 0 k ++ List.range' k (J-k+1) := by
          simpa only [zero_add, show k+(J-k+1) = J+1 by omega] using
            (List.range'_append_1 (s := 0) (m := k) (n := J-k+1)).symm
        _ = _ := by rw [← List.range_eq_range', List.range'_succ]
    obtain ⟨v,eq⟩ := split
    change (Alg.firstSome (List.range (J+1)) f).prob L _ ≤ ε
    rw [eq]
    apply Alg.prob_firstSome_good
    · intro j hj q out
      have lt := List.mem_range.mp hj
      have close : Real.log (X j : ℝ)/2 ≤ u + 1/(128*n) :=
        (lt_of_not_ge (below j lt)).le.trans (le_add_of_nonneg_right (by positivity))
      exact (accepted (by omega) out).2.2 close
    · change ((trial (X k)).bind fun out =>
          Alg.step [] (out.map fun _ => pad k)).prob L
          (fun o => ¬ ∃ q ∈ o, CertifiedValue n u q) ≤ ε
      rw [Alg.prob_bind_step]
      refine (Alg.prob_mono (ans := L.ans) ?_).trans (complete k (by omega) hk)
      rintro (_ | a) out bad
      · rfl
      · exact False.elim (bad ⟨pad k,rfl,(accepted (by omega) (Alg.out_bind.mpr
            ⟨some a,out,Alg.out_step.mpr rfl⟩)).2.2 closek⟩)

end SubexponentialFiltration
