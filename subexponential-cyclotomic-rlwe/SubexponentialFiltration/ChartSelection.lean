import SubexponentialFiltration.PrimePowerDigits
import SubexponentialFiltration.ValueGrid
import QL.Text.Alg.Loops.Attempts

namespace SubexponentialFiltration

open QL
open scoped ENNReal

def selectMaxChart : List (ResidueLine × ℚ) → Option (ResidueLine × ℚ)
  | [] => none
  | a :: l => match selectMaxChart l with
    | none => some a
    | some b => if a.2 ≥ b.2 then some a else some b

theorem selectMaxChart_spec (l : List (ResidueLine × ℚ)) :
    (selectMaxChart l = none ↔ l = []) ∧
      ∀ a, selectMaxChart l = some a → a ∈ l ∧ ∀ b ∈ l, b.2 ≤ a.2 := by
  induction l with
  | nil => simp [selectMaxChart]
  | cons c l ih =>
    unfold selectMaxChart
    cases h : selectMaxChart l with
    | none =>
      have nil : l = [] := ih.1.mp h
      subst l
      simp
    | some d =>
      have hd := ih.2 d h
      by_cases le : c.2 ≥ d.2
      · simp only [ite_eq_left le]
        refine ⟨by simp,?_⟩
        rintro a eq
        cases eq
        refine ⟨List.mem_cons_self,?_⟩
        intro b bm
        rcases List.mem_cons.mp bm with rfl | bm
        · exact le_rfl
        · exact (hd.2 b bm).trans le
      · simp only [ite_eq_right le]
        refine ⟨by simp,?_⟩
        rintro a eq
        cases eq
        refine ⟨List.mem_cons_of_mem _ hd.1,?_⟩
        intro b bm
        rcases List.mem_cons.mp bm with rfl | bm
        · exact le_of_not_ge le
        · exact hd.2 b bm

theorem chartScores_strict {n : ℕ} {u v : ℝ} {hi lo : ℚ}
    (large : CertifiedValue n u hi) (small : CertifiedValue n v lo)
    (gap : v+1/(32*(n : ℝ)) < u) : lo < hi := by
  have h := small.2.2.trans_lt (gap.trans_le large.2.1)
  by_contra! eq
  have le := Real.log_le_log (Rat.cast_pos.mpr large.1) (Rat.cast_le.mpr eq)
  linarith only [h,le]

theorem events_mapTry_good {S : Interface} {β γ : Type}
    (L : Laws S) (l : List β) (f : β → Alg S (Option γ)) (P : β → γ → Prop) {r : ℝ≥0∞}
    (budget : ∀ a ∈ l, (f a).prob L (fun o => ¬ ∃ y ∈ o, P a y) ≤ r) :
    (Alg.mapTry l f).prob L (fun o => ¬ ∃ results ∈ o, List.Forall₂ P l results) ≤ l.length*r := by
  let I := List.Forall₂ P
  let step (x : β) (acc : List γ) := (f x).bind fun o =>
    pure (o.elim (.inr () : List γ ⊕ Unit) fun y => .inl (acc ++ [y]))
  have h := Alg.prob_forEachUntil_le (P := fun _ : Unit => False)
    (E := L.fn 0) (ans := L.ans) (l := l) (k := step) I (fun _ => r)
    (s := []) (List.Forall₂.nil) (fun u a v acc eq inv => by
      change (step a acc).prob L _ ≤ _
      unfold step
      rw [Alg.prob_bind]
      refine (Alg.prob_mono (ans := L.ans) ?_).trans (budget a (by simp [eq]))
      rintro (_ | c) _ fail
      · simp
      · intro yes
        obtain ⟨b,eq',hb⟩ := yes
        have hc : c = b := by simpa using eq'
        subst b
        have t : List.Forall₂ P (u ++ [a]) (acc ++ [c]) := by
          clear eq fail
          induction inv with
          | nil => exact List.Forall₂.cons hb List.Forall₂.nil
          | cons h _ ih => exact .cons h ih
        exact fail t)
  change ((Alg.forEachUntil l [] step).bind fun s => pure s.getLeft?).prob L _ ≤ _
  rw [Alg.prob_bind]
  refine (Alg.prob_mono (ans := L.ans) ?_).trans (h.trans_eq (by simp))
  rintro (_ | _) _ bad <;> simp_all [I]

/-- Score exactly the enumerated charts. A missing score returns
failure. The tie rule is fixed and the proof uses strict separation. -/
noncomputable def selectResidueChart {S : Interface} (l : List ResidueLine)
    (score : ResidueLine → Alg S (Option ℚ)) : Alg S (Option ResidueLine) :=
  (Alg.mapTry l score).bind fun o =>
    Alg.step [] (o.bind fun values => (selectMaxChart (l.zip values)).map Prod.fst)

theorem selectResidueChart_probability {S : Interface} (L : Laws S) (l : List ResidueLine)
    (score : ResidueLine → Alg S (Option ℚ)) (value : ResidueLine → ℝ)
    (best : ResidueLine) (bestMem : best ∈ l) {n : ℕ} {r : ℝ≥0∞}
    (gap : ∀ b ∈ l, b ≠ best → value b+1/(32*(n : ℝ)) < value best)
    (budget : ∀ a ∈ l, (score a).prob L (fun o => ¬ ∃ y ∈ o, CertifiedValue n (value a) y) ≤ r) :
    (selectResidueChart l score).prob L (· ≠ some best) ≤ l.length*r := by
  unfold selectResidueChart
  rw [Alg.prob_bind_step]
  refine (Alg.prob_mono (ans := L.ans) ?_).trans (events_mapTry_good L l score
    (fun a y => CertifiedValue n (value a) y) budget)
  intro a _ bad
  rintro ⟨vals,ha,inv⟩
  have eq : a = some vals := ha
  subst a
  have good := List.forall₂_iff_zip.mp inv
  have found : ∃ (v : ℚ), (best,v) ∈ l.zip vals := by
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem bestMem
    have hv : j < vals.length := by rw [← good.1]; exact hj
    have hz : j < (l.zip vals).length := by rw [List.length_zip,good.1,min_self]; exact hv
    exact ⟨vals[j],List.mem_iff_getElem.mpr ⟨j,hz,by simp [List.getElem_zip,e]⟩⟩
  obtain ⟨v,hv⟩ := found
  cases sel : selectMaxChart (l.zip vals) with
  | none =>
    have nil := (selectMaxChart_spec (l.zip vals)).1.mp sel
    simp [nil] at hv
  | some b =>
    have chosen := (selectMaxChart_spec (l.zip vals)).2 b sel
    by_cases bbest : b.1 = best
    · exact bad (by simp [sel,bbest])
    · have mm : b.1 ∈ l := by
        obtain ⟨j,hj,e⟩ := List.getElem_of_mem chosen.1
        have h : j < l.length := by
          rw [List.length_zip,← good.1,min_self] at hj
          exact hj
        exact List.mem_iff_getElem.mpr ⟨j,h,by
          have z := congrArg Prod.fst e
          simpa [List.getElem_zip] using z⟩
      have lt := chartScores_strict (good.2 hv) (good.2 chosen.1) (gap _ mm bbest)
      exact (not_lt_of_ge (chosen.2 _ hv) lt).elim

end SubexponentialFiltration
