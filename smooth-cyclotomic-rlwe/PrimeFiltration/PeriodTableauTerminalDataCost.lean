import PrimeFiltration.PeriodTableauTerminalProgram
import PrimeFiltration.PeriodFilteredRoundingCenterCost

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix

private abbrev TerminalForm (n r : ℕ) := Matrix (Fin r) (Fin r) (Fin n → ℚ)

theorem writtenFormProjectCoefficients_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {c : Γ.ι → ℚ} {A B T X Y : ∀ i, TerminalForm (n i) (r i)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hc : Poly Γ c)
    (hA : Poly Γ A) (hB : Poly Γ B) (hT : Poly Γ T) (hX : Poly Γ X) (hY : Poly Γ Y) :
    Poly Γ fun i => A i + B i + c i • T i - X i - Y i := by
  let er := PolyEnum.fin hr
  let en := PolyEnum.fin hn
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam en.weaken.weaken
  let Δ := ((Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)).all fun q => Fin (n q.1.1)
  have i : Poly Δ fun q => q.1.1.2.1 := Poly.var.weaken.weaken
  have j : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have a : Poly Δ fun q => q.2.1 := Poly.var
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  have atEntry {M : ∀ i, TerminalForm (n i) (r i)} (hM : Poly Γ M) :
      Poly Δ fun q => M q.1.1.1 q.1.1.2.1 q.1.2.1 q.2.1 :=
    ((hM.weaken.weaken.weaken.app i).app j).app a
  exact (((atEntry hA).rat_add (atEntry hB)).rat_add
    (hc.weaken.weaken.weaken.rat_mul (atEntry hT))).rat_sub (atEntry hX) |>.rat_sub (atEntry hY)

theorem writtenTableauTerminalTarget_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {P : ∀ i, Matrix (Fin (r i) × Fin (r i)) (Fin (r i) × Fin (r i)) ℚ}
    {lam₀ : Γ.ι → ℚ} {T F Ψ K : ∀ i, TerminalForm (n i) (r i)}
    {history : ∀ i, List (TerminalForm (n i) (r i))}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hP : Poly Γ P) (hLam : Poly Γ lam₀)
    (hT : Poly Γ T) (hF : Poly Γ F) (hΨ : Poly Γ Ψ) (hK : Poly Γ K)
    (hHistory : Poly Γ history) :
    Poly Γ fun i => writtenTableauTerminalTarget (P i) (lam₀ i) (T i) (F i) (Ψ i) (K i) (history i) := by
  let Q i := (recomputeTableauState (P i) (K i) (history i)).2
  have hQ : Poly Γ Q := (recomputeTableauState_poly (PolyEnum.fin hn) hr hP hK hHistory).snd
  have residual : Poly Γ fun i => K i - Q i := by
    let er := PolyEnum.fin hr
    apply Poly.lam er
    apply Poly.lam er.weaken
    apply Poly.lam (PolyEnum.fin hn).weaken.weaken
    simp only [Matrix.sub_apply, Pi.sub_apply]
    let Δ := ((Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)).all fun q => Fin (n q.1.1)
    have i : Poly Δ fun q => q.1.1.2.1 := Poly.var.weaken.weaken
    have j : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
    have a : Poly Δ fun q => q.2.1 := Poly.var
    have atEntry {M : ∀ i, TerminalForm (n i) (r i)} (hM : Poly Γ M) :
        Poly Δ fun q => M q.1.1.1 q.1.1.2.1 q.1.2.1 q.2.1 :=
      ((hM.weaken.weaken.weaken.app i).app j).app a
    exact (atEntry hK).rat_sub (atEntry hQ)
  have proj := writtenTableauProjection_poly hn hr hP residual
  exact writtenFormProjectCoefficients_poly hn hr ((Poly.const (3 : ℚ)).rat_mul hLam)
    hQ proj hT hΨ hF

theorem writtenFilteredRoundedSum_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {α : Γ.ι → Type} [∀ i, Enc (α i)] {s : ∀ i, α i → ℕ}
    {L : ∀ i (a : α i), Fin (r i) → Fin (r i) → Fin (s i a) → ℚ}
    {B : ∀ i, Finset (α i)}
    {χ : ∀ i (a : α i), Fin (s i a) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hB : Poly Γ B)
    (hs : PolyU (Γ.all α) fun q => s q.1 q.2.1)
    (hL : Poly (Γ.all α) fun q => L q.1 q.2.1)
    (hχ : Poly (Γ.all α) fun q => χ q.1 q.2.1) :
    Poly Γ fun i => ∑ a ∈ B i, periodRoundingLift (L i a) (χ i a) := by
  let er := PolyEnum.fin hr
  let en := PolyEnum.fin hn
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam en.weaken.weaken
  simp only [Matrix.sum_apply, Finset.sum_apply]
  let Δ := ((Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)).all fun q => Fin (n q.1.1)
  have i : Poly Δ fun q => q.1.1.2.1 := Poly.var.weaken.weaken
  have j : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have t : Poly Δ fun q => q.2.1 := Poly.var
  have subset : Poly Δ fun q => B q.1.1.1 := hB.weaken.weaken.weaken
  apply Poly.finset_sum (Poly.const (1 : ℚ)) subset
  let Δ' := Δ.ext (fun q => α q.1.1.1) fun q a => a ∈ B q.1.1.1
  have member : Δ'.Le (Γ.all α) (fun q => ⟨q.1.1.1.1,q.2.1,trivial⟩) :=
    Ctx.Le.refl.ext.ext.ext.ext.cut (Poly.var (Γ := Δ)) (fun _ => trivial)
  have lifted := (periodRoundingLift_poly hn.weaken hs hr.weaken hL hχ).le member
  exact ((lifted.app i.weaken).app j.weaken).app t.weaken


theorem writtenTableauHighSet_poly {Γ : Ctx} {δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i))
    (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i))) :
    Poly Γ fun i => writtenTableauHighSet (hg i) (j i) := by
  let α i := AlphaEven (hg i) (2*j i)
  let Δ := Γ.all α
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have ha : PolyEnum Γ α := PolyEnum.alphaEven (hg := hg) hδ hg' hm roomBound
  have sz : Poly Δ fun q => q.2.1.1.size := Poly.var.val.alpha_size
  have t : Poly Γ fun i => tg (δ i) (g i) := hg'.nat_mul (hδ.toPoly.nat_sub hg')
  have lim : Poly Γ fun i => eStar (tg (δ i) (g i)) :=
    ((Poly.const 4).nat_mul t).nat_add (Poly.const 8)
  have compare : Poly Δ fun q => eStar (tg (δ q.1) (g q.1)) ≤ q.2.1.1.size :=
    lim.weaken.nat_le sz
  exact (Poly.finset_univ ha).finset_filter (compare.le (Ctx.Le.extMono (fun _ _ _ => trivial)))

theorem writtenTableauTerminalPair_poly {Γ : Ctx} {n r batch count : Γ.ι → ℕ}
    {F G Ψ Q : ∀ i, TerminalForm (n i) (r i)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hb : Poly Γ batch) (hc : Poly Γ count)
    (hF : Poly Γ F) (hG : Poly Γ G) (hΨ : Poly Γ Ψ) (hQ : Poly Γ Q) :
    Poly Γ fun i =>
      let integral := F i + G i
      (integral, ((2 * (count i * batch i) : ℕ) : ℚ) • Q i +
        ((2*r i : ℕ) : ℚ) • (integral + Ψ i - Q i)) := by
  let er := PolyEnum.fin hr
  let en := PolyEnum.fin hn
  let Δ := ((Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)).all fun q => Fin (n q.1.1)
  have i : Poly Δ fun q => q.1.1.2.1 := Poly.var.weaken.weaken
  have j : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have a : Poly Δ fun q => q.2.1 := Poly.var
  have atEntry {M : ∀ i, TerminalForm (n i) (r i)} (hM : Poly Γ M) :
      Poly Δ fun q => M q.1.1.1 q.1.1.2.1 q.1.2.1 q.2.1 :=
    ((hM.weaken.weaken.weaken.app i).app j).app a
  have scale₁ : Poly Γ fun q => ((2 * (count q * batch q) : ℕ) : ℚ) := by
    poly
  have scale₂ : Poly Γ fun q => ((2*r q : ℕ) : ℚ) := by
    have := hr.toPoly
    poly
  apply Poly.mk
  · apply Poly.lam er
    apply Poly.lam er.weaken
    apply Poly.lam en.weaken.weaken
    exact (atEntry hF).rat_add (atEntry hG)
  · apply Poly.lam er
    apply Poly.lam er.weaken
    apply Poly.lam en.weaken.weaken
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    exact (scale₁.weaken.weaken.weaken.rat_mul (atEntry hQ)).rat_add
      (scale₂.weaken.weaken.weaken.rat_mul
        ((((atEntry hF).rat_add (atEntry hG)).rat_add (atEntry hΨ)).rat_sub (atEntry hQ)))

end PrimeFiltration.OneField
