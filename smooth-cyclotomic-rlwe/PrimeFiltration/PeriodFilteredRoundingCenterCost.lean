import PrimeFiltration.PeriodFilteredRoundingCenter
import PrimeFiltration.PeriodFilteredRoundingMapsCost

namespace PrimeFiltration.OneField
open QL Matrix

private theorem halfComponent_poly {Γ : Ctx} {n r u : Γ.ι → ℕ}
    {P : ∀ i, Fin (u i) → Fin (r i) → Fin (r i) → ℚ}
    {Y : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hu : PolyU Γ u) (hP : Poly Γ P) (hY : Poly Γ Y) :
    Poly Γ fun i k t => (1/2 : ℚ) * ∑ a, ∑ b, P i k a b * Y i a b t := by
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  apply Poly.lam (PolyEnum.fin hu)
  apply Poly.lam en.weaken
  apply (Poly.const (1/2 : ℚ)).rat_mul
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ er.weaken.weaken)
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ er.weaken.weaken.weaken)
  exact (((hP.weaken.weaken.weaken.weaken.app Poly.var.weaken.weaken.weaken).app
    Poly.var.weaken).app Poly.var).rat_mul
    (((hY.weaken.weaken.weaken.weaken.app Poly.var.weaken).app Poly.var).app
      Poly.var.weaken.weaken)

variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, LinearOrder (α i)]
    [∀ i, Enc (α i)]

set_option maxHeartbeats 1200000 in
/-- Recompute the center at polynomial bit cost from the written target
and the supplied state, with polynomially enumerated shapes. -/
theorem writtenFilteredCenter_poly {n r : Γ.ι → ℕ} {s : ∀ i, α i → ℕ}
    {B : ∀ i, Finset (α i)} {a : ∀ i, α i}
    {X : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {L : ∀ i (b : α i), Fin (r i) → Fin (r i) → Fin (s i b) → ℚ}
    {P : ∀ i (b : α i), Fin (s i b) → Fin (r i) → Fin (r i) → ℚ}
    {χ : ∀ i (b : α i), Fin (s i b) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hB : Poly Γ B) (hX : Poly Γ X)
    (hs : PolyU (Γ.all α) fun p => s p.1 p.2.1) (haSize : PolyU Γ fun i => s i (a i))
    (hL : Poly (Γ.all α) fun p => L p.1 p.2.1)
    (hc : Poly (Γ.all α) fun p => χ p.1 p.2.1)
    (hP : Poly Γ fun i => P i (a i))
    (order : Poly (Γ.all α) fun p => p.2.1 < a p.1) :
    Poly Γ fun i => writtenFilteredCenter (B i) (X i) (L i) (P i) (χ i) (a i) := by
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  let Δ := ((Γ.all fun i => Fin (r i)).all fun p => Fin (r p.1)).all fun p => Fin (n p.1.1)
  have i : Poly Δ fun p => p.1.1.2.1 := Poly.var.weaken.weaken
  have j : Poly Δ fun p => p.1.2.1 := Poly.var.weaken
  have t : Poly Δ fun p => p.2.1 := Poly.var
  have residual : Poly Γ fun q => X q -
      ∑ b ∈ B q with b < a q, periodRoundingLift (L q b) (χ q b) := by
    apply Poly.lam er
    apply Poly.lam er.weaken
    apply Poly.lam en.weaken.weaken
    simp only [Matrix.sub_apply, Matrix.sum_apply, Pi.sub_apply, Finset.sum_apply]
    apply (((hX.weaken.weaken.weaken.app i).app j).app t).rat_sub
    have filterBound : Poly (Γ.ext α fun q b => b ∈ B q) fun p => p.2.1 < a p.1 :=
      order.le (Ctx.Le.extMono (fun _ _ _ => trivial))
    have filtered : Poly Γ fun q => (B q).filter (· < a q) := hB.finset_filter filterBound
    have subset : Poly Δ fun p => (B p.1.1.1).filter (· < a p.1.1.1) :=
      filtered.weaken.weaken.weaken
    apply Poly.finset_sum (Poly.const (1 : ℚ)) subset
    let Δ' := Δ.ext (fun p => α p.1.1.1) fun p b => b ∈ (B p.1.1.1).filter (· < a p.1.1.1)
    have member : Δ'.Le (Γ.all α) (fun p => ⟨p.1.1.1.1,p.2.1,trivial⟩) :=
      Ctx.Le.refl.ext.ext.ext.ext.cut (Poly.var (Γ := Δ)) (fun _ => trivial)
    have lifted := (periodRoundingLift_poly hn.weaken hs hr.weaken hL hc).le member
    exact ((lifted.app i.weaken).app j.weaken).app t.weaken
  exact halfComponent_poly hn hr haSize hP residual

end PrimeFiltration.OneField
