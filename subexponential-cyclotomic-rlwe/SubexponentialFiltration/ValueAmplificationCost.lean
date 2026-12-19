import SubexponentialFiltration.ValueAmplification
import QL.Run.Short.Tactic
import QL.Data.Number.Rat

namespace SubexponentialFiltration

open QL
open scoped ENNReal

private theorem mergeValue_assoc (a b c : Option ℚ) :
    mergeValue (mergeValue a b) c = mergeValue a (mergeValue b c) := by
  cases a <;> cases b <;> cases c <;> simp [mergeValue,min_assoc]

private theorem mergeValue_choice (a b : Option ℚ) :
    mergeValue a b = a ∨ mergeValue a b = b := by
  cases a <;> cases b
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl rfl
  rename_i a b
  by_cases h : a ≤ b
  · exact .inl (by simp [mergeValue,min_eq_left h])
  · exact .inr (by simp [mergeValue,min_eq_right (le_of_not_ge h)])

theorem mergeValue_poly {Γ : Ctx} {a b : Γ.ι → Option ℚ} (ha : Poly Γ a) (hb : Poly Γ b) :
    Poly Γ (fun i => mergeValue (a i) (b i)) := by
  let Δ := Γ.ext (fun _ => ℚ) (fun i x => a i = some x)
  let Ξ := Δ.ext (fun _ => ℚ) (fun i y => b i.1 = some y)
  let k (i : Γ.ι) (x : ℚ) := (b i).elim (some x) (fun y => some (min x y))
  have x : Poly Δ (fun p => p.2.1) := Poly.var
  have y : Poly Ξ (fun p => p.2.1) := Poly.var
  have h₁ : Poly Δ (fun p => k p.1 p.2.1) :=
    Poly.option_elim (f := fun (p : Δ.ι) y => some (min p.2.1 y)) hb.weaken x.some.weakenSub
      (Poly.rat_min (Γ := Ξ) x.weaken y).some
  have h₂ := Poly.option_elim (f := k) ha hb.weakenSub h₁
  exact h₂.congr (fun i => by cases a i <;> cases eb : b i <;> simp [k,mergeValue,eb])

/-- Use a single running minimum, so the retained state fits the size
bound of one trial answer. -/
noncomputable def amplifyValueLoop {S : Interface} (trial : Alg S (Option ℚ)) (j : ℕ) : Alg S (Option ℚ) :=
  Alg.forEach (List.replicate j ()) none fun _ current =>
    trial.bind fun reply => Alg.step [] (mergeValue current reply)

theorem amplifyValueLoop_wp {S : Interface} (trial : Alg S (Option ℚ)) (L : Laws S) (j : ℕ)
    (f : Option ℚ → ℝ≥0∞) :
    (amplifyValueLoop trial j).wp (L.fn 0) 0 f = (amplifyValue trial j).wp (L.fn 0) 0 f := by
  have loop (s : Option ℚ) : (Alg.forEach (List.replicate j ()) s fun _ current =>
      trial.bind fun reply => Alg.step [] (mergeValue current reply)).wp (L.fn 0) 0 f =
        (amplifyValue trial j).wp (L.fn 0) 0 (fun a => f (mergeValue s a)) := by
    induction j generalizing s with
    | zero =>
      rw [List.replicate_zero,Alg.wp_forEach_nil (L.good 0),zero_add,amplifyValue]
      cases s <;> rfl
    | succ j ih =>
      rw [List.replicate_succ,Alg.wp_forEach_cons (L.good 0),zero_add,amplifyValue]
      simp only [Alg.wp_bind,Alg.wp_step,ih,mergeValue_assoc]
  exact loop none

theorem amplifyValueLoop_feas {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {trial : ∀ i, Alg (S i) (Option ℚ)} {j : Γ.ι → ℕ}
    (hj : PolyU Γ j) (ht : Feas Γ ans trial) :
    Feas Γ ans fun i => amplifyValueLoop (trial i) (j i) := by
  let l (i : Γ.ι) := List.replicate (j i) ()
  let I (i : Γ.ι) (_ : List Unit) (a : Option ℚ) := a = none ∨ (trial i).Out (ans i) a
  let step (i : Γ.ι) (_ : Unit) (s : Option ℚ) := (trial i).bind fun r => Alg.step [] (mergeValue s r)
  obtain ⟨H,hH,short⟩ := ht.small
  have small : Small Γ (fun _ => Option ℚ) (fun i s => ∃ u v, l i = u ++ v ∧ I i u s) := by
    refine .of_le ((PBd.const (leafCount (none : Option ℚ))).max hH) ?_
    intro i s h
    obtain ⟨_,_,_,e | out⟩ := h
    · exact e ▸ le_max_left _ _
    · exact (short i _ out).trans (le_max_right _ _)
  let Δ := Γ.ext (fun _ => Unit × Option ℚ) (fun i p =>
    ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2)
  have comp : Feas Δ (fun i => ans i.1) (fun i => step i.1 i.2.1.1 i.2.1.2) := by
    have state : Poly Δ (fun i => i.2.1) := Poly.var
    have current := state.snd
    have calls : Feas Δ (fun i => ans i.1) (fun i => trial i.1) := ht.weaken
    exact calls.bind (.step [] (mergeValue_poly current.weaken Poly.var))
  unfold amplifyValueLoop
  refine Feas.forEach (f := step) I (fun _ => .inl rfl) ?_ small
    (Poly.list_replicate hj (QL.Poly.const ())) Poly.none comp
  intro i u _ v s _ hs y trace
  obtain ⟨a,out,result⟩ := Alg.out_bind.mp trace
  have eq := Alg.out_step.mp result
  rw [eq]
  exact (mergeValue_choice s a).elim (fun h => h.symm ▸ hs) (fun h => Or.inr (h.symm ▸ out))

end SubexponentialFiltration
