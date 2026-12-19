import PrimeFiltration.PeriodImprovementOuterStateTransition
import PrimeFiltration.PeriodImprovementRoundCost

namespace PrimeFiltration.OneField

open QL

/-- Feasibility of the actual guarded step follows from feasibility of
one round in the context where the guard requires it. -/
theorem writtenImprovementOuterStep_feas {Γ : Ctx} {n r δ : Γ.ι → ℕ}
    {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {Θ : Γ.ι → ℕ} {target : Γ.ι → ℚ} {c : ∀ i, WrittenNormalizedMajorant (n i) (r i)}
    {round : ∀ i, WrittenNormalizedMajorant (n i) (r i) →
      Alg (S i) (Option (WrittenImprovementOutput (n i) (r i) (δ i)))}
    (hΘ : Poly Γ Θ) (hTarget : Poly Γ target) (hc : Poly Γ c)
    (time : Feas (Γ.sub fun i => ¬(c i).2.2 ≤ (Θ i : ℚ)^22*target i)
      (fun i => ans i.1) fun i => round i.1 (c i.1)) :
    Feas Γ ans fun i => writtenImprovementOuterStep (Θ i) (target i) (round i) (c i) := by
  let yes : Γ.ι → Prop := fun i => (c i).2.2 ≤ (Θ i : ℚ)^22*target i
  let B := Γ.sub fun i => ¬yes i
  let X := fun (p : B.ι) => WrittenNormalizedMajorant (n p.1) (r p.1)
  let Y := fun (p : B.ι) => WrittenImprovementOutput (n p.1) (r p.1) (δ p.1)
  let Δ := B.ext (fun i => Option (Y i)) fun i o => (round i.1 (c i.1)).Out (ans i.1) o
  let Ω := Δ.ext (fun q => Y q.1) fun q y => q.2.1 = some y
  have sel : Poly Γ yes := hc.snd.snd.rat_le
    ((hΘ.rat_natCast.rat_pow (Poly.un_const 22)).rat_mul hTarget)
  unfold writtenImprovementOuterStep
  apply Feas.ite sel
  · exact Feas.pure hc.weakenSub.inl.inr.some
  · apply time.bind
    apply Feas.pure
    have opt : Poly Δ fun q => q.2.1 := Poly.var
    have arg : Poly Ω fun q => q.2.1 := Poly.var
    let convert (q : Δ.ι) : Y q.1 → X q.1 ⊕ Y q.1 :=
      Sum.elim Sum.inl (fun a => Sum.inr (Sum.inr a))
    have value : Poly Ω fun q => some (convert q.1 q.2.1) := by
      apply Poly.some
      exact (Poly.sumCases (Γ := Ω) (f := fun _ => Sum.inl) (g := fun _ a => Sum.inr (Sum.inr a))
        arg Poly.var.inl Poly.var.inr.inr).congr fun q => by cases q.2.1 <;> rfl
    refine (Poly.optionCases (Γ := Δ) (b := fun q => (none : Option (X q.1 ⊕ Y q.1)))
      (f := fun q y => some (convert q y)) opt Poly.none value).congr ?_
    intro q
    cases q.2.1 <;> rfl

end PrimeFiltration.OneField
