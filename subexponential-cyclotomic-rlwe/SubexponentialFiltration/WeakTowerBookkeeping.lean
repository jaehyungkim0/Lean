import SubexponentialFiltration.WeakTowerHost

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField

noncomputable abbrev weakTowerBaseBits := Ctx.given (fun q : WeakTowerQuery 0 => q.1)
noncomputable abbrev weakTowerNodeBits := Ctx.given (fun p : Σ j, WeakTowerQuery (j+1) => p.2.1)

theorem weakTowerLocalQueries (cs : ℕ) :
    ∃ᵈ e : ℕ,
      (∀ (o : SmoothTowerOrigin) X (q : WeakTowerQuery 0), q.1.1 = o → leafCount q.1.2.2 ≤ X →
        (weakTowerBase q).Asks (baseAns cs) (fun r => (InterfaceCode.q r).size ≤
          (leafCount o+(2*weakInstanceDepth o+3)+X+3)^e)) ∧
      (∀ (o : SmoothTowerOrigin) X j (q : WeakTowerQuery (j+1)), q.1.1 = o → leafCount q.1.2.2 ≤ X →
        (weakTowerBody j q).Asks ((baseAns cs).add (weakTowerCorrect j))
          (Sum.elim (fun r => (InterfaceCode.q r).size ≤ (leafCount o+(2*weakInstanceDepth o+3)+X+3)^e)
            (fun _ => True))) := by
  have data₀ : Poly weakTowerBaseBits (fun q => q.1) := Poly.given
  have data₁ : Poly weakTowerNodeBits (fun p => p.2.1) := Poly.given
  obtain ⟨_,b₀,asks₀⟩ := weakTowerBase_querySize cs data₀
  obtain ⟨_,b₁,asks₁⟩ := (weakTowerBody_feas cs data₁).queries
  obtain ⟨e₀,_,range₀⟩ := b₀.exists_le_base 0
  obtain ⟨e₁,_,range₁⟩ := b₁.exists_le_base 0
  refine ⟨max e₀ e₁, ?_, ?_⟩
  · intro o X q source size
    let cap := leafCount o+(2*weakInstanceDepth o+3)+X+3
    have room : 3 ≤ cap := Nat.le_add_left _ _
    have lt : weakTowerBaseBits.sz q < cap := (weakTowerLength_le o q source size).trans_lt
      (Nat.lt_add_of_pos_right (by decide : 0 < 3))
    have bound := (range₀ q cap room (by simpa using lt)).trans
      (Nat.pow_le_pow_right (by omega : 0 < cap) (le_max_left e₀ e₁))
    exact (asks₀ q).mono (fun _ h => h.trans bound)
  · intro o X j q source size
    let cap := leafCount o+(2*weakInstanceDepth o+3)+X+3
    have room : 3 ≤ cap := Nat.le_add_left _ _
    have lt : weakTowerNodeBits.sz ⟨j,q⟩ < cap := (weakTowerLength_le o q source size).trans_lt
      (Nat.lt_add_of_pos_right (by decide : 0 < 3))
    have bound := (range₁ ⟨j,q⟩ cap room (by simpa using lt)).trans
      (Nat.pow_le_pow_right (by omega : 0 < cap) (le_max_right e₀ e₁))
    let ok : (SamplingAndCoins ⊞ weakTowerSig j).Query → Prop :=
      Sum.elim (fun r => (InterfaceCode.q r).size ≤ cap^max e₀ e₁) (fun _ => True)
    refine (asks₁ (⟨j,q⟩ : weakTowerNodeBits.ι)).mono (ok' := ok) ?_
    intro r h
    cases r with
    | inl r => exact (Nat.le_add_left _ _).trans (h.trans bound)
    | inr r => trivial

end SubexponentialFiltration
