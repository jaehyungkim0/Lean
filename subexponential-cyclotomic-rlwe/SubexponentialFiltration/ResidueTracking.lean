import SubexponentialFiltration.ChartSelection

namespace SubexponentialFiltration

open QL
open scoped ENNReal

/-- One branch per digit. At depth one the entire projective line is
enumerated, and subsequently only children of the selected chart. -/
noncomputable def trackResidueLine {S : Interface}
    (p : ℕ) (score : ℕ → ResidueLine → Alg S (Option ℚ)) :
    ℕ → Alg S (Option ResidueLine)
  | 0 => selectResidueChart (baseResidueLines p) (score 1)
  | t+1 => (trackResidueLine p score t).andThen fun prev =>
    selectResidueChart (liftResidueLines p (t+1) prev) (score (t+2))

theorem trackResidueLine_probability {S : Interface} (L : Laws S)
    {p n : ℕ} (hp : 1 < p) (score : ℕ → ResidueLine → Alg S (Option ℚ))
    (value : ℕ → ResidueLine → ℝ) (best : ℕ → ResidueLine) (depth : ℕ)
    (valid : ∀ t ≤ depth, ValidResidueLine p (t+1) (best t))
    (follows : ∀ t < depth, (best (t+1)).1 = (best t).1 ∧ (best (t+1)).2 % p^(t+1) = (best t).2)
    (gap : ∀ t ≤ depth, ∀ b, ValidResidueLine p (t+1) b → b ≠ best t →
      value (t+1) b+1/(32*(n : ℝ)) < value (t+1) (best t))
    {eps : ℝ≥0∞}
    (budget : ∀ t ≤ depth, ∀ a, ValidResidueLine p (t+1) a →
      (score (t+1) a).prob L (fun o => ¬ ∃ v ∈ o, CertifiedValue n (value (t+1) a) v) ≤ eps) :
    (trackResidueLine p score depth).prob L (· ≠ some (best depth)) ≤ (((depth+1)*p+1 : ℕ) : ℝ≥0∞)*eps := by
  induction depth with
  | zero =>
    have v := mem_baseResidueLines (zero_lt_one.trans hp) (best 0)
    have h := selectResidueChart_probability (n := n) L (baseResidueLines p) (score 1) (value 1)
      (best 0) (v.mpr (valid 0 le_rfl))
      (fun b hb => gap 0 le_rfl b ((mem_baseResidueLines (zero_lt_one.trans hp) b).mp hb))
      (fun a ha => budget 0 le_rfl a ((mem_baseResidueLines (zero_lt_one.trans hp) a).mp ha))
    simpa only [trackResidueLine,baseResidueLines_length,zero_add,one_mul] using h
  | succ d ih =>
    have init := ih (fun t ht => valid t (by omega)) (fun t ht => follows t (by omega))
      (fun t ht => gap t (by omega)) (fun t ht => budget t (by omega))
    let l := liftResidueLines p (d+1) (best d)
    have same := follows d (by omega)
    have mem : best (d+1) ∈ l := (mem_liftResidueLines hp (by omega) (valid d (by omega)) _).mpr
      ⟨valid (d+1) le_rfl,same.1,same.2⟩
    have chartValid (b : ResidueLine) (hb : b ∈ l) : ValidResidueLine p (d+2) b :=
      ((mem_liftResidueLines hp (by omega) (valid d (by omega)) b).mp hb).1
    have step := selectResidueChart_probability (n := n) L l (score (d+2)) (value (d+2))
      (best (d+1)) mem (fun b hb => gap (d+1) le_rfl b (chartValid b hb))
      (fun b hb => budget (d+1) le_rfl b (chartValid b hb))
    have step' : (selectResidueChart l (score (d+2))).prob L (· ≠ some (best (d+1))) ≤ p*eps := by
      simpa only [l,liftResidueLines_length] using step
    unfold trackResidueLine Alg.andThen
    refine (Alg.prob_bind_le (E := L.fn 0) (ans := L.ans) init (r' := p*eps) (fun a _ e => ?_)).trans_eq ?_
    · rw [not_not.mp e]
      exact step'
    · push_cast
      ring

end SubexponentialFiltration
