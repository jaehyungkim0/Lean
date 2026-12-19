import PrimeFiltration.PeriodBoundedRankDescent
import QL.Run.Short.Lists

namespace PrimeFiltration.OneField

open QL

/-- The same bounded rank descent has a feasible text whenever each
state can be encoded within the stated size invariant. -/
theorem periodBoundedRankDescent_feas {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {σ α : Γ.ι → Type} [∀ i, Enc (σ i)] [∀ i, Enc (α i)]
    {ans : ∀ i, AllowedAnswers (S i)} {N : Γ.ι → ℕ}
    {step : ∀ i, σ i → Alg (S i) (Option (σ i ⊕ α i))} {s : ∀ i, σ i}
    (I : ∀ i, σ i → Prop) (measure : ∀ i, σ i → ℕ) (attempts : PolyU Γ N)
    (input : Poly Γ s) (hb : Feas (Γ.ext σ I) (fun p => ans p.1) fun p => step p.1 p.2.1)
    (small : Small Γ σ I) (rank : PBd Γ fun i => measure i (s i))
    (init : ∀ i, I i (s i))
    (next : ∀ i u v, I i u → (step i u).Out (ans i) (some (.inl v)) → I i v ∧ measure i v < measure i u) :
    Feas Γ ans fun i => periodBoundedRankDescent (N i) (step i) (s i) := by
  refine Feas.loop_measure I measure input ?_ small rank init fun i u v invariant out =>
    next i u v invariant (periodBoundedRankBody_continue out)
  unfold periodBoundedRankBody
  apply (Feas.tries attempts.weaken hb).bind
  apply Feas.pure
  let B := Γ.ext σ I
  let Δ := B.ext (fun p => Option (σ p.1 ⊕ α p.1))
    (fun p => (Alg.tries (N p.1) (step p.1 p.2.1)).Out (ans p.1))
  let Ω := Δ.ext (fun p => σ p.1.1 ⊕ α p.1.1) (fun p o => p.2.1 = some o)
  have opt : Poly Δ fun p => p.2.1 := Poly.var
  have sum : Poly Ω fun p => p.2.1 := Poly.var
  have empty : Poly (Δ.sub fun p => p.2.1 = none)
      (fun p => (.inr none : σ p.1.1.1 ⊕ Option (α p.1.1.1))) := Poly.none.inr
  refine (Poly.optionCases (b := fun (p : Δ.ι) => (.inr none : σ p.1.1 ⊕ Option (α p.1.1)))
    (f := fun _ => Sum.elim Sum.inl (fun a => .inr (some a))) opt empty ?_).congr ?_
  · exact (Poly.sumCases (f := fun _ => Sum.inl) (g := fun _ a => Sum.inr (some a))
      sum Poly.var.inl Poly.var.some.inr).congr fun p => by cases p.2.1 <;> rfl
  · intro p
    cases p.2.1 <;> rfl

end PrimeFiltration.OneField
