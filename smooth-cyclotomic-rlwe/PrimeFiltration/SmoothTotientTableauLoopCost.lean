import PrimeFiltration.SmoothTotientTableauLoop
import PrimeFiltration.SmoothTotientTableauCoinCost
import QL.Run.Short.Lists

namespace PrimeFiltration
open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField OneField

local_rules Feas

variable {Γ : Ctx} {m N n δ j R g : Γ.ι → ℕ} [∀ i, NeZero (m i)] {b : Γ.ι → ℚ}
    {D : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}

private abbrev topTab (δ g j : ℕ) := SST ((2*j) • ω δ g)
private abbrev bottomTab (δ g j : ℕ) := SST (j • ω δ g)
private abbrev batchCount (n δ j g : ℕ) := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)

set_option maxHeartbeats 2100000 in
/-- A polynomial bound on the sizes of accepted histories suffices for
whole-loop feasibility in the fair-coin computation model. -/
theorem smoothTableauHistoryLoop_uniform_feas_of_small
    {K₁ : ∀ i, WrittenCovariance (n := n i) (r := Enumeration.card (topTab (δ i) (g i) (j i)))}
    (cs : ℕ)
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i))
    (hm : PolyU Γ m) (hN : PolyU Γ N) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g)
    (hj : PolyU Γ j) (ht : PolyU Γ fun i => tg (δ i) (g i)) (hc : Poly Γ fun i => cLow (δ i))
    (hs : PolyU Γ fun i => batchCount (n i) (δ i) (j i) (g i))
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hb : Poly Γ b) (hD : Poly Γ D) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hK : Poly Γ K₁) (hR : PolyU Γ R)
    (Good : ∀ i, WrittenCovarianceHistory (n i) (Enumeration.card (topTab (δ i) (g i) (j i))) → Prop)
    (init : ∀ i, Good i [])
    (step : ∀ i hist, Good i hist → hist.length < R i →
      let e := Enumeration.equiv (topTab (δ i) (g i) (j i))
      let f := Enumeration.equiv (bottomTab (δ i) (g i) (j i))
      let B := nextTableauCovariance (rationalTableauProject (hg i) e) (K₁ i) hist
      (smoothTableauCoinTrial (m := m i) (b i) (D i) (T i) (one i) (x i) (hg i) e f B).Sure (baseAns cs)
        fun o => ∀ D ∈ o, Good i (hist ++ [D]))
    (small : Small Γ (fun i => WrittenCovarianceHistory (n i) (Enumeration.card (topTab (δ i) (g i) (j i))))
      fun i hist => Good i hist ∧ hist.length ≤ R i) :
    Feas Γ (fun _ => baseAns cs) fun i => smoothTableauHistoryLoop (m i) (b i) (D i) (T i) (one i) (x i) (hg i)
      (Enumeration.equiv (topTab (δ i) (g i) (j i))) (Enumeration.equiv (bottomTab (δ i) (g i) (j i)))
      (K₁ i) (R i) := by
  let r i := Enumeration.card (topTab (δ i) (g i) (j i))
  let V i := WrittenCovarianceHistory (n i) (r i)
  let L i := List.range (R i)
  let I (i) (l : List ℕ) (o : Option (V i)) := ∀ hist ∈ o, Good i hist ∧ hist.length = l.length
  have smallOpts : Small Γ (fun i => Option (V i)) fun i o => ∃ a c, L i = a++c ∧ I i a o := by
    refine small.option.mono ?_
    rintro i o ⟨a,c,eq,good⟩ hist hh
    have hlen := congrArg List.length eq
    simp only [L, List.length_range, List.length_append] at hlen
    exact ⟨(good hist hh).1, (good hist hh).2.trans_le (by omega)⟩
  unfold smoothTableauHistoryLoop
  refine Feas.forEach I (fun i hist eq => Option.some.inj eq ▸ ⟨init i,rfl⟩) ?_ smallOpts
    hR.list_range (Poly.nil.some) ?_
  · intro i l k v o eq ok
    obtain ⟨rfl, klt⟩ := List.range_eq_append_cons eq
    cases o with
    | none => intro out hout; simp [I, Alg.out_pure.mp hout]
    | some hist =>
      intro out hout next hout'
      have ⟨good,lengthEq⟩ := ok hist rfl
      have cout : hist.length < R i := lengthEq ▸ klt
      obtain ⟨ret, hret, hresult⟩ := Alg.out_bind.mp hout
      have result := (Alg.out_step.mp hresult).symm.trans hout'
      cases ret with
      | none => contradiction
      | some D =>
        have new : hist ++ [D] = next := Option.some.inj result
        subst next
        exact ⟨step i hist good cout _ (Alg.out_tries hret) D rfl, by simp [lengthEq]⟩
  · let Δ := Γ.ext (fun i => ℕ × Option (V i)) fun i z => ∃ l v, L i = l++z.1::v ∧ I i l z.2
    let run (q : Δ.ι) (o : Option (V q.1)) := smoothTableauHistoryRound (m q.1) (b q.1) (D q.1) (T q.1) (one q.1) (x q.1)
      (hg q.1) (Enumeration.equiv (topTab (δ q.1) (g q.1) (j q.1)))
      (Enumeration.equiv (bottomTab (δ q.1) (g q.1) (j q.1))) (K₁ q.1) (R q.1+1) o
    have hOpt : Poly Δ fun q => q.2.1.2 := Poly.var.snd
    change Feas Δ (fun _ => baseAns cs) fun q => run q q.2.1.2
    refine (Feas.option_elim (Γ := Δ) (t := fun q => (pure none : Alg SamplingAndCoins (Option (V q.1))))
      (f := fun q hist => run q (some hist)) hOpt (Feas.pure Poly.none) ?_).congr ?_
    · let Ω := Δ.ext (fun i => V i.1) fun i hist => i.2.1.2 = some hist
      have highRoom : PBd Γ fun i => room (δ i) (2*j i) :=
        roomBound.of_le fun i => room_mono (δ i) (by omega)
      have h2j : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
      have frame := Flags.power hδ hg' h2j.toPoly highRoom fun _ => le_rfl
      have P := rationalTableauProject_poly hg hδ hg' hj roomBound
      have hh : Poly Ω fun i => i.2.1 := Poly.var
      have B := nextTableauCovariance_poly (PolyEnum.fin hn).weaken.weaken frame.enum.enumCard.weaken.weaken
        P.weaken.weaken hK.weaken.weaken hh
      have localTrial := smoothTableauCoinTrial_uniform_feas (Γ := Ω) cs (fun i => hg i.1.1) hm.weaken.weaken hN.weaken.weaken
        hn.weaken.weaken hδ.weaken.weaken hg'.weaken.weaken hj.weaken.weaken ht.weaken.weaken
        hc.weaken.weaken hs.weaken.weaken roomBound.weaken.weaken hb.weaken.weaken
        hD.weaken.weaken hT.weaken.weaken ho.weaken.weaken hx.weaken.weaken B
      have tries := Feas.tries hR.weaken.weaken.un_succ localTrial
      refine tries.bind (Feas.step [] ?_)
      let Δ' := Ω.all fun i => Option (WrittenCovariance (n := n i.1.1) (r := r i.1.1))
      have answer : Poly Δ' fun i => i.2.1 := Poly.var
      have update := Poly.option_map (Γ := Δ') (f := fun i D => i.1.2.1 ++ [D]) answer
        (hh.weaken.weaken.list_append (Poly.var.cons Poly.nil))
      exact update.extMono fun _ _ _ => trivial
    · intro q
      cases q.2.1.2 <;> rfl

end PrimeFiltration
