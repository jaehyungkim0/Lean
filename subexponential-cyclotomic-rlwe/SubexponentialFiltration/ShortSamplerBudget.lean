import SubexponentialFiltration.ShortSampler

namespace SubexponentialFiltration

open QL QL.Alg QL.Sampler QL.ModuleLattices Crypto
open scoped ENNReal

/-- Local-clock prep attempts retain the index of the first acceptable
output. On that branch the charge includes all earlier failed attempts. -/
noncomputable def indexedPrep (e₀ : ℕ × ℕ) (R : ℕ) (k : GramKey) (j fuel : ℕ) :
    Alg Programs (Option (GramAux k × ℕ)) :=
  Alg.firstSome (List.range' j fuel) fun i =>
    (shortPrep e₀ R k).bind fun out => .pure (out.map fun X => (X,i))

noncomputable def meteredSample (e₀ : ℕ × ℕ) (e R : ℕ) (I : SamplingInstance) (left : ℕ) :
    Alg Programs (Option ((Fin I.D → ℤ) × ℕ)) :=
  (indexedPrep e₀ R I.key 0 (left/R-1)).andThen fun s =>
    (shortDraw e₀ e R I s.1).bind fun a => .pure (a.map fun z => (z,(s.2+2)*R))

theorem indexedPrep_sure {e₀ : ℕ × ℕ} {R j fuel : ℕ} {k : GramKey} {ans : AllowedAnswers Programs}
    {P : GramAux k → Prop} (cert : (shortPrep e₀ R k).Sure ans (fun o => ∀ y ∈ o, P y)) :
    (indexedPrep e₀ R k j fuel).Sure ans
      (fun out => ∀ s ∈ out, P s.1 ∧ j ≤ s.2 ∧ s.2 < j+fuel) := by
  unfold indexedPrep
  refine Alg.sure_firstSome fun i mem => ?_
  obtain ⟨idx,hi,rfl⟩ := List.mem_range'.mp mem
  exact cert.bind fun o ok => .pure fun s hs => by
    obtain ⟨X,hX,rfl⟩ := Option.mem_map.mp hs
    exact ⟨ok X hX,by dsimp; omega,by dsimp; omega⟩

theorem meteredSample_timely (e₀ : ℕ × ℕ) (e R : ℕ) (I : SamplingInstance) (left : ℕ)
    (ans : AllowedAnswers Programs) :
    (meteredSample e₀ e R I left).Sure ans (fun out => ∀ a ∈ out, a.2 ≤ left) := by
  have prep := indexedPrep_sure (e₀ := e₀) (R := R) (k := I.key) (j := 0) (fuel := left/R-1)
    (P := fun _ => True) (ans := ans) (fun _ _ _ _ => trivial)
  unfold meteredSample
  refine Alg.Sure.bind prep ?_
  rintro (_ | s) ok
  · exact .pure (by simp)
  · have index := (ok s rfl).2.2
    refine Alg.Sure.bind (P := fun _ => True) (fun _ _ => trivial) fun _ _ =>
      .pure fun a mem => ?_
    obtain ⟨z,_,rfl⟩ := Option.mem_map.mp mem
    exact (Nat.mul_le_mul_right R (show s.2+2 ≤ left/R by omega)).trans (Nat.div_mul_le_self ..)

theorem meteredSample_brief (e₀ : ℕ × ℕ) (e R : ℕ) (I : SamplingInstance) (left : ℕ)
    (ans : AllowedAnswers Programs) :
    (meteredSample e₀ e R I left).Sure ans
      (fun out => ∀ a ∈ out, Common.Letter.possible (samplers (wordCs e)) (.inr I) (some a.1)) := by
  unfold meteredSample
  refine Alg.Sure.bind (P := fun _ => True) (fun _ _ => trivial) ?_
  rintro (_ | s) _
  · exact .pure (by simp)
  · exact (shortDraw_brief e₀ e R I s.1 ans).bind fun y ok => .pure fun a mem => by
      obtain ⟨z,hz,rfl⟩ := Option.mem_map.mp mem
      exact ok z hz

set_option maxHeartbeats 1600000 in
private theorem wp_draw_paid {e₀ : ℕ × ℕ} {e C R M left : ℕ}
    {A₀ A₁ : Prog Empty Empty} {I : SamplingInstance} {Aux}
    (valid : I.Valid) (dim : I.D ≠ 0) (formats : Formats e₀ e C A₀ A₁ Aux)
    (need : needOf e₀ C I ≤ M) (cut : 2*M ≤ R) {X : GramAux I.key} (aux : Aux I.key X)
    (g : (Fin I.D → ℤ) → ℝ≥0∞) (cost : ℝ≥0∞) :
    (shortDraw e₀ e R I X).wp ((programLaws A₀ A₁).fn 0) 0
      (·.elim (left+1) (fun a => cost+g a)) ≤
        cost + ⨆ ν ∈ gaussians (wordCs e) I, ∑' o, ν o * o.elim 0 g := by
  classical
  let law := programLaws A₀ A₁
  let draw := shortDraw e₀ e R I X
  let f (o : Option (Fin I.D → ℤ)) := o.elim 0 g
  let u (o : Option (Fin I.D → ℤ)) : ℝ≥0∞ := @ite ℝ≥0∞ (o = none) (Classical.propDecidable _) 1 0
  have never := shortDraw_total valid dim formats need cut aux
  have gauss := shortDraw_gaussian valid dim formats need cut aux g
  change draw.wp (law.fn 0) 0 _ ≤ _
  have add : draw.wp (law.fn 0) 0 (f + (left+1 : ℝ≥0∞) • u) ≤
      ⨆ ν ∈ gaussians (wordCs e) I, ∑' o, ν o * o.elim 0 g := by
    have drop : draw.wp (law.fn 0) 0 ((left+1 : ℝ≥0∞) • u) ≤ 0 := by
      refine ((upper_laws law).wp_mul (t := draw) (left+1) u).trans ?_
      exact (mul_le_mul' le_rfl never).trans_eq (mul_zero _)
    exact (((upper_laws law).wp_add (t := draw) f _).trans (add_le_add gauss drop)).trans_eq (add_zero _)
  refine (wp_le_add (law.good 0) (t := draw) (c := cost)
    (g := f + (left+1 : ℝ≥0∞) • u) ?_).trans (add_le_add le_rfl add)
  rintro (_ | a) _
  · simp [f,u,smul_eq_mul]
  · simp [f,u,smul_eq_mul]

/-- The geometric retry charge is bounded by three local budgets, even
when every attempt fails and the remaining global budget is used up. -/
private theorem indexedPrep_charge {e₀ : ℕ × ℕ} {R left : ℕ} {k : GramKey}
    {A₀ A₁ : Prog Empty Empty} {P : GramAux k → Prop}
    (cert : (shortPrep e₀ R k).Sure (programLaws A₀ A₁).ans (fun o => ∀ y ∈ o, P y))
    (half : (shortPrep e₀ R k).prob (programLaws A₀ A₁) (· = none) ≤ (1/2 : ℝ≥0∞))
    {f : Option (GramAux k × ℕ) → ℝ≥0∞} {G : ℝ≥0∞}
    (fail : f none ≤ left+1)
    (pass : ∀ X j, P X → f (some (X,j)) ≤ ((j+2)*R : ℕ)+G)
    (n j : ℕ) (tail : left+1 ≤ (j+n+2)*R) :
    (indexedPrep e₀ R k j n).wp ((programLaws A₀ A₁).fn 0) 0 f ≤ ((j+3)*R : ℕ)+G := by
  let law := programLaws A₀ A₁
  let A := shortPrep e₀ R k
  induction n generalizing j with
  | zero =>
    have cap : left+1 ≤ (j+3)*R := tail.trans (Nat.mul_le_mul_right R (by omega))
    unfold indexedPrep Alg.firstSome
    rw [List.range'_zero,Alg.wp_bind,Alg.wp_forEachUntil_nil (law.good 0)]
    rw [zero_add,Alg.wp_pure]
    refine fail.trans ?_
    exact (by exact_mod_cast cap : (left+1 : ℝ≥0∞) ≤ ((j+3)*R : ℕ)).trans le_self_add
  | succ n ih =>
    unfold indexedPrep
    rw [List.range'_succ, Alg.wp_firstSome_cons (law.good 0)]
    erw [Alg.wp_bind]
    simp only [Alg.wp_pure]
    let g := fun out : Option (GramAux k) =>
      (out.map fun X => (X,j)).elim ((indexedPrep e₀ R k (j+1) n).wp (law.fn 0) 0 f) (fun X => f (some X))
    change A.wp (law.fn 0) 0 g ≤ _
    have remaining := ih (j+1) (by rw [show j + 1 + n + 2 = j + (n+1) + 2 by omega]; exact tail)
    have paid : A.wp (law.fn 0) 0 g ≤ (A.prob law (· = none)) * (2*R) + (((j+2)*R : ℕ)+G) := by
      refine wp_le_prob (P := (· = none)) ?_ ?_
      · rintro (_ | X) _ eq
        · exact remaining.trans_eq (by push_cast; ring)
        · cases eq
      · rintro (_ | X) trace ok
        · exact (ok rfl).elim
        · exact pass X j (cert _ trace X rfl)
    calc
      _ ≤ (A.prob law (· = none)) * (2*R) + (((j+2)*R : ℕ)+G) := paid
      _ ≤ (1/2 : ℝ≥0∞) * (2*R) + (((j+2)*R : ℕ)+G) :=
        add_le_add (mul_le_mul' half le_rfl) le_rfl
      _ = _ := by
        rw [← mul_assoc (1/2 : ℝ≥0∞) 2, ENNReal.div_mul_cancel (by norm_num) (by norm_num),one_mul]
        push_cast
        ring

theorem meteredSample_mean {e₀ : ℕ × ℕ} {e C R M : ℕ}
    {A₀ A₁ : Prog Empty Empty} {I : SamplingInstance} {Aux}
    (valid : I.Valid) (dim : I.D ≠ 0) (formats : Formats e₀ e C A₀ A₁ Aux)
    (need : needOf e₀ C I ≤ M) (cut : 2*M ≤ R) (pos : 0 < R)
    (left : ℕ) (g : (Fin I.D → ℤ) → ℝ≥0∞) :
    (meteredSample e₀ e R I left).wp ((programLaws A₀ A₁).fn 0) 0
      (fun out => out.elim (left+1) fun a => a.2+g a.1) ≤
        (3*R : ℕ) + ⨆ ν ∈ gaussians (wordCs e) I, ∑' o, ν o * o.elim 0 g := by
  let law := programLaws A₀ A₁
  have cert := shortPrep_correct valid dim formats need cut
  have half := shortPrep_half valid dim formats need cut
  have room : left+1 ≤ (left/R-1+2)*R := by
    have a : left < (left/R+1)*R := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (left/R))
    exact (Nat.succ_le_of_lt a).trans (Nat.mul_le_mul_right R (by omega))
  unfold meteredSample Alg.andThen
  rw [Alg.wp_bind]
  let G := ⨆ ν ∈ gaussians (wordCs e) I, ∑' o, ν o * o.elim 0 g
  refine (indexedPrep_charge cert half (left := left) (G := G) ?_ (fun X j hx => ?_) _ _
    (by simpa only [Nat.zero_add] using room)).trans_eq ?_
  · rfl
  · have upper := wp_draw_paid (left := left) valid dim formats need cut hx g (((j+2)*R : ℕ) : ℝ≥0∞)
    erw [Alg.wp_bind]
    refine (le_of_eq ?_).trans upper
    apply congrArg ((shortDraw e₀ e R I X).wp (law.fn 0) 0)
    funext a
    cases a <;> rfl
  · rfl

end SubexponentialFiltration
