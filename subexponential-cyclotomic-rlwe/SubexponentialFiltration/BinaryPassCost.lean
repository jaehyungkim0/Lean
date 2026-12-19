import SubexponentialFiltration.BinaryPass
import QL.Run.Short.Lists

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField

set_option maxHeartbeats 3000000 in
theorem binaryPass_feas {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {n attempts : Γ.ι → ℕ}
    {indices : Γ.ι → List ℕ} {degree : Γ.ι → ℕ → ℕ}
    {initial : ∀ i, BinaryRows (n i)}
    {step : ∀ i j, BinaryRows (n i) → Alg (S i) (Option (StoredRow (n i) (degree i j)))}
    (I : ∀ i, List ℕ → BinaryRows (n i) → Prop)
    (start : ∀ i, I i [] (initial i))
    (preserve : ∀ i u j v rows, indices i = u ++ j :: v → I i u rows →
      ∀ a, (step i j rows).Out (ans i) (some a) → I i (u ++ [j]) (⟨degree i j,a⟩ :: rows))
    (small : Small Γ (fun i => BinaryRows (n i)) (fun i s => ∃ u v, indices i = u ++ v ∧ I i u s))
    (hi : Poly Γ indices) (hs : Poly Γ initial) (ht : PolyU Γ attempts)
    : let Δ := Γ.ext (fun i => ℕ × BinaryRows (n i)) (fun i p => ∃ u v, indices i = u ++ p.1 :: v ∧ I i u p.2)
      Poly Δ (fun p => degree p.1 p.2.1.1) →
      Feas Δ (fun p => ans p.1) (fun p => step p.1 p.2.1.1 p.2.1.2) →
      Feas Γ ans fun i => binaryPass (indices i) (degree i) (attempts i) (initial i) (step i) := by
  intro Δ hj run
  let go (i : Γ.ι) (j : ℕ) (rows : BinaryRows (n i)) : Alg (S i) (BinaryRows (n i) ⊕ Unit) :=
    (Alg.tries (attempts i) (step i j rows)).bind fun a =>
      Alg.step [] (a.elim (.inr ()) fun s => .inl (⟨degree i j,s⟩ :: rows))
  have hr : Poly Δ (fun p => p.2.1.2) := (Poly.var : Poly Δ (fun p => p.2.1)).snd
  have hgo : Feas Δ (fun p => ans p.1) (fun p => go p.1 p.2.1.1 p.2.1.2) := by
    unfold go
    refine (Feas.tries ht.weaken run).bind ?_
    apply Feas.step []
    apply Poly.option_elim Poly.var (Poly.inr (QL.Poly.const ()))
    apply Poly.inl
    refine Poly.cons ?_ hr.weaken.weaken
    refine Poly.sigma_mk ?_ ?_
    · exact hj.weaken.weaken
    · exact Poly.var
  have loop : Feas Γ ans fun i => Alg.forEachUntil (indices i) (initial i) (go i) :=
    Feas.forEachUntil I start (fun i u j v rows next eq inv out => by
      obtain ⟨a,ha,h⟩ := Alg.out_bind.mp out
      have e := Alg.out_step.mp h
      cases a with
      | none => contradiction
      | some a =>
        injection e with he
        exact he ▸ preserve i u j v rows eq inv a (Alg.out_tries ha)) small hi hs hgo
  unfold binaryPass
  refine loop.bind ?_
  apply Feas.step []
  exact Poly.sum_elim Poly.var (Poly.some Poly.var) Poly.none

end SubexponentialFiltration
