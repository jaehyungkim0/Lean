import PrimeFiltration.SmoothTotientRankOneChain

namespace PrimeFiltration
open QL QL.P01 Matrix OneField RankOne

local_rules Feas

/-- A uniform bound on the written states of the bounded rank-one chain
suffices for the chain's total feasibility. The maximum tensor exponent
is charged by value. -/
theorem smoothRankOneChain_feas {Γ : Ctx} {p n J : Γ.ι → ℕ} (cs : ℕ)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 1}
    {seed : ∀ i, (Fin (n i) → ℚ) × ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hJ : PolyU Γ J) (hPower : PolyU Γ fun i => 2^J i)
    (hT : Poly Γ T) (hOne : Poly Γ one) (hx : Poly Γ x) (hseed : Poly Γ seed)
    (P : ∀ i, ℕ → (Fin (n i) → ℚ) × ℚ → Prop)
    (initial : ∀ i, P i 0 (seed i))
    (step : ∀ i j, j < J i → ∀ a, P i j a →
      (smoothRootPowerAlg (p i) (T i) (one i) (x i) (2^(J i-(j+1))) a).Sure (baseAns cs)
        fun o => ∀ b ∈ o, P i (j+1) b)
    (small : Small Γ (fun i => (Fin (n i) → ℚ) × ℚ) fun i a => ∃ j ≤ J i, P i j a) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      smoothRankOneChain (p i) (T i) (one i) (x i) (J i) (seed i) := by
  let A i := (Fin (n i) → ℚ) × ℚ
  let I (i) (u : List ℕ) (o : Option (A i)) := ∀ a ∈ o, P i u.length a
  let L i := List.range (J i)
  have hL : Poly Γ L := hJ.list_range
  have smallOpts : Small Γ (fun i => Option (A i)) fun i o => ∃ u v, L i = u++v ∧ I i u o := by
    refine small.option.mono ?_
    rintro i o ⟨u,v,e,hi⟩ a ha
    have len := congrArg List.length e
    simp only [L, List.length_range, List.length_append] at len
    exact ⟨u.length, by omega, hi a ha⟩
  unfold smoothRankOneChain
  refine Feas.forEach I (fun i a ok => Option.some.inj ok ▸ initial i) ?_ smallOpts hL hseed.some ?_
  · intro i u j v o pos all
    obtain ⟨rfl,hj⟩ := List.range_eq_append_cons pos
    cases o with
    | none => intro out hout; simp [I, Alg.out_pure.mp hout]
    | some a =>
      intro out hout b h
      have someOut := h ▸ hout
      have earlier := Alg.out_tries someOut
      simpa only [List.length_append, List.length_singleton] using
        step i u.length hj a (all a rfl) (some b) earlier b rfl
  · apply Feas.option_elim Poly.var.snd
    · exact Feas.pure Poly.none
    · let Δ := Γ.ext (fun i => ℕ × Option (A i)) fun i z => ∃ u v, L i = u++z.1::v ∧ I i u z.2
      let Δ' := Δ.ext (fun i => A i.1) fun i a => i.2.1.2 = some a
      have j0 : Poly Δ fun i => i.2.1.1 := Poly.var.fst
      have j : Poly Δ' fun i => i.1.2.1.1 := j0.weaken
      have len : Poly Δ' fun i => J i.1.1 - (i.1.2.1.1+1) :=
        hJ.toPoly.weaken.weaken.nat_sub j.nat_succ
      have unary : PolyU Δ' fun i => J i.1.1 - (i.1.2.1.1+1) :=
        PolyU.of_le len hJ.weaken.weaken fun _ => Nat.sub_le _ _
      have pow : PolyU Δ' fun i => 2^(J i.1.1-(i.1.2.1.1+1)) :=
        PolyU.of_le ((Poly.const 2).nat_pow unary) hPower.weaken.weaken fun _ =>
          Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      exact Feas.tries hJ.weaken.weaken.un_succ
        (smoothRootPowerAlg_feas cs hp.weaken.weaken hn.weaken.weaken pow hT.weaken.weaken hOne.weaken.weaken
          hx.weaken.weaken Poly.var)

end PrimeFiltration
