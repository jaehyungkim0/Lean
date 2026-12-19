import PrimeFiltration.PeriodFilteredRoundingLoop
import QL.Run.Short.Lists

namespace PrimeFiltration.OneField
open QL

variable {Γ : Ctx} {α : Γ.ι → Type} {τ : ∀ i, α i → Type}
    [∀ i, DecidableEq (α i)] [∀ i, Enc (α i)] [∀ i, Enc.Injective (α i)]
    [∀ i, Enumeration (α i)] [∀ i a, Enc (τ i a)]

set_option maxHeartbeats 1800000 in
/-- Whole-loop feasibility follows from a uniform bound on the reachable
encodings and feasibility of an attempt with one such state. -/
theorem filteredRoundingLoop_feas_of_small (cs : ℕ)
    {trial : ∀ i, (a : α i) → (∀ b, τ i b) → Alg SamplingAndCoins (Option (τ i a))}
    {l : ∀ i, List (α i)} {start : ∀ i b, τ i b}
    (hl : Poly Γ l) (hstart : Poly Γ start)
    (Good : ∀ i, List (α i) → (∀ b, τ i b) → Prop)
    (init : ∀ i, Good i [] (start i))
    (maintain : ∀ i pre a post χ, l i = pre ++ a :: post → Good i pre χ →
      (trial i a χ).Sure (baseAns cs) fun o => ∀ u ∈ o, Good i (pre ++ [a]) (Function.update χ a u))
    (small : Small Γ (fun i => ∀ b, τ i b)
      fun i χ => ∃ pre post, l i = pre ++ post ∧ Good i pre χ)
    (localTrial :
      let Δ := Γ.ext (fun i => α i × (∀ b, τ i b))
        (fun i q => ∃ pre post, l i = pre ++ q.1 :: post ∧ Good i pre q.2)
      Feas Δ (fun _ => baseAns cs) fun q => trial q.1 q.2.1.1 q.2.1.2) :
    Feas Γ (fun _ => baseAns cs) fun i => filteredRoundingLoop (trial i) (l i) (start i) := by
  let V i := ∀ b, τ i b
  let I (i) (pre : List (α i)) (o : Option (V i)) := ∀ χ ∈ o, Good i pre χ
  let Step i := filteredRoundingRound (trial i) ((l i).length+2)
  have smallOpts : Small Γ (fun i => Option (V i)) fun i o => ∃ a c, l i = a++c ∧ I i a o := by
    apply small.option.mono
    rintro i o ⟨pre,post,e,inv⟩ χ get
    exact ⟨pre,post,e,inv χ get⟩
  unfold filteredRoundingLoop
  refine Feas.forEach I (fun i χ eq => Option.some.inj eq ▸ init i) ?_ smallOpts hl hstart.some ?_
  · intro i pre a post o split before
    cases o with
    | none =>
      intro out hout χ hχ
      have hn : out = none := Alg.out_pure.mp hout
      rw [hn] at hχ
      contradiction
    | some χ =>
      intro out hout χ' get
      obtain ⟨res, outRes, outEq⟩ := Alg.out_bind.mp hout
      have eq := (Alg.out_step.mp outEq).symm.trans get
      cases res with
      | none => contradiction
      | some u =>
        have hχ : Function.update χ a u = χ' := Option.some.inj eq
        exact hχ ▸ maintain i pre a post χ split (before χ rfl) _ (Alg.out_tries outRes) u rfl
  · let Δ := Γ.ext (fun i => α i × Option (V i)) fun i q =>
      ∃ pre post, l i = pre ++ q.1 :: post ∧ I i pre q.2
    let run (q : Δ.ι) (o : Option (V q.1)) := Step q.1 q.2.1.1 o
    have hOpt : Poly Δ fun q => q.2.1.2 := Poly.var.snd
    change Feas Δ (fun _ => baseAns cs) fun q => run q q.2.1.2
    refine (Feas.option_elim (Γ := Δ) (t := fun q => (pure none : Alg SamplingAndCoins (Option (V q.1))))
      (f := fun q χ => run q (some χ)) hOpt (Feas.pure Poly.none) ?_).congr ?_
    · let Ω := Δ.ext (fun q => V q.1) fun q χ => q.2.1.2 = some χ
      have hα : Poly Ω fun q => q.1.2.1.1 := Poly.var.weaken.fst
      have hχ : Poly Ω fun q => q.2.1 := Poly.var
      let localCtx := Γ.ext (fun i => α i × V i) fun i q =>
        ∃ pre post, l i = pre ++ q.1 :: post ∧ Good i pre q.2
      have attach : Ω.Le localCtx (fun q => ⟨q.1.1, (q.1.2.1.1,q.2.1), by
          obtain ⟨pre,post,e,g⟩ := q.1.2.2
          exact ⟨pre,post,e,g q.2.1 q.2.2⟩⟩) :=
        Ctx.Le.refl.ext.ext.cut (hα.mk hχ) fun q => by
          obtain ⟨pre,post,e,g⟩ := q.1.2.2
          exact ⟨pre,post,e,g q.2.1 q.2.2⟩
      have atState := localTrial.le attach
      have tries := Feas.tries hl.weaken.weaken.un_length.un_succ.un_succ atState
      refine tries.bind (Feas.step [] ?_)
      let Ω' := Ω.all fun q => Option (τ q.1.1 q.1.2.1.1)
      have hx : Poly Ω' fun q => q.2.1 := Poly.var
      have out := Poly.option_map (Γ := Ω') (f := fun q u =>
        Function.update q.1.2.1 q.1.1.2.1.1 u) hx
        (hχ.weaken.weaken.update hα.weaken.weaken Poly.var)
      exact out.extMono fun _ _ _ => trivial
    · intro q
      cases q.2.1.2 <;> rfl

end PrimeFiltration.OneField
