import SubexponentialFiltration.GeneralFormCost
import SubexponentialFiltration.GeneralFormSize
import SubexponentialFiltration.ShearCallLaws
import QL.Run.Short.Subst
import QL.Close.Vegas.Solves

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix

theorem generalPlaneAsk_feas {Γ : Ctx} {S : Γ.ι → Interface}
    [∀ i, InterfaceCode (S i)] {n : Γ.ι → ℕ} {ans : ∀ i, AllowedAnswers (S i ⊞ generalPlaneSig (n i))}
    {q : ∀ i, GeneralPlaneRequest (n i)} (hq : Poly Γ q)
    (small : Small Γ (fun i => Option (WrittenPlaneForm (n i))) (fun i => ans i (.inr (q i)))) :
    Feas Γ ans fun i => Alg.ask (S := S i ⊞ generalPlaneSig (n i)) (.inr (q i)) :=
  Feas.ask ((PolyT.const _).cons hq) small

theorem liftShearCall_feas {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    (cs power : ℕ) {room : Γ.ι → ℕ} (space : PBd Γ room) {ans : ∀ i, AllowedAnswers (generalPlaneSig (n i))}
    {α : Γ.ι → Type} [∀ i, Enc (α i)] {run : ∀ i, Alg (WrittenImprovementSig (n i)) (α i)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (ho : Poly Γ one)
    (raw : Feas Γ (fun i => (baseAns cs).add (sizedPlaneAnswers (n i) power (room i))) run)
    (reply : ∀ i w a, ans i (tableWrittenFreePlane (T i) (one i) w,w.2.2) a →
      sizedPlaneAnswers (n i) power (room i) w (shearReply a)) :
    Feas Γ (fun i => (baseAns cs).add (ans i)) fun i => (run i).subst (liftShearCall (T i) (one i)) := by
  let askable i q := (run i).Asked ((baseAns cs).add (sizedPlaneAnswers (n i) power (room i))) q
  refine raw.subst (ans' := fun i => (baseAns cs).add (ans i))
    (h := fun i => liftShearCall (T i) (one i)) ?_ ?_ ?_
  · refine Feas.query_add (Γ := Γ) (S := fun _ => SamplingAndCoins)
      (S' := fun i => writtenPlaneSig (n i)) (T := fun i => PlaneBodySig (n i))
      (ans := fun i => (baseAns cs).add (ans i)) (P := askable) (h := fun i => liftShearCall (T i) (one i)) ?_ ?_
    · let Δ := Γ.query (fun _ => SamplingAndCoins) fun i q => askable i (.inl q)
      let q (i : Δ.ι) := i.2.1
      have hq : PolyT Δ fun i => InterfaceCode.q (q i) := Poly.query
      obtain ⟨B,hB,size⟩ := exists_answers cs hq.2
      exact Feas.ask ((PolyT.const _).cons hq) (Small.of_le hB (fun i a ha => size i (q i) le_rfl a ha))
    · let Δ := Γ.query (fun i => writtenPlaneSig (n i)) fun i w => askable i (.inr w)
      let w (i : Δ.ι) : WrittenShearQuery (n i.1) := i.2.1
      let q (i : Δ.ι) := (tableWrittenFreePlane (T i.1) (one i.1) (w i),(w i).2.2)
      have hw : Poly Δ w := Poly.var
      have hq : Poly Δ q := (tableWrittenFreePlane_poly hn.weaken hT.weaken ho.weaken hw).mk hw.snd.snd
      have small : Small Δ (fun i => Option (WrittenPlaneForm (n i.1))) (fun i => ans i.1 (q i)) := by
        apply Small.of_le ((PBd.const 1).add (((space.weaken.add (.const 1)).add hw.leafCount).pow power))
        intro i a ha
        have bound := reply i.1 (w i) a ha
        have convert : leafCount a ≤ 1+leafCount (shearReply a) := by
          cases a with
          | none =>
            change 2 ≤ 1+leafCount (shearReply (n := n i.1) none)
            have len := BinaryTree.size_pos (QL.enc (shearReply (n := n i.1) none))
            change 0 < leafCount (shearReply (n := n i.1) none) at len
            omega
          | some H =>
            change 2+leafCount H ≤ 1+(1+leafCount H)
            omega
        exact convert.trans (Nat.add_le_add_left bound 1)
      refine (generalPlaneAsk_feas hq small).bind ?_
      apply Feas.step []
      have zero : Poly Γ (fun i => (0 : WrittenPlaneForm (n i))) :=
        Poly.lam (PolyEnum.fin (Poly.un_const 2)) (Poly.lam (PolyEnum.fin (Poly.un_const 2))
          (Poly.lam (PolyEnum.fin hn.weaken.weaken) (QL.Poly.const (0 : ℚ))))
      exact Poly.option_elim Poly.var zero.weaken.weaken.weakenSub.inl Poly.var.inl
  · intro i q asked
    cases q with
    | inl q => exact Alg.Sure.ask (fun _ h => h)
    | inr w =>
      refine Alg.Sure.bind (P := ans i (tableWrittenFreePlane (T i) (one i) w,w.2.2))
        (Alg.Sure.ask (fun _ h => h)) ?_
      intro a h
      apply Alg.Sure.step
      exact reply i w a h
  · intro i q
    cases q <;> trivial

end SubexponentialFiltration
