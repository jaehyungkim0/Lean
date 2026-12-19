import PrimeFiltration.PeriodDegreePoint
import QL.Data.ZModule.Basis

namespace PrimeFiltration.OneField

open QL Matrix Module

set_option maxHeartbeats 1400000 in
theorem writtenSaturatedGram_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {H : ∀ i, WrittenCovariance (n := n i) (r := δ i)}
    {Y : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hH : Poly Γ H) (hY : Poly Γ Y) :
    Poly Γ fun i => writtenSaturatedGram (T i) (H i) (Y i) := by
  let r i := finrank ℤ (Y i)
  let er := PolyEnum.fin hY.un_zrank
  let v i := rankBasis (r i) (Y i)
  have hv : Poly Γ v := hY.rankBasis er
  apply Poly.lam er
  apply Poly.lam er.weaken
  let Δ := (Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)
  have j : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have k : Poly Δ fun q => q.2.1 := Poly.var
  have l := hv.weaken.weaken.app j
  have h := hv.weaken.weaken.app k
  have applied : Poly Δ fun q => fun a => periodDotProduct (T q.1.1) (H q.1.1 a) (v q.1.1 q.2.1) := by
    apply Poly.lam (PolyEnum.fin hδ).weaken.weaken
    exact periodDotProduct_poly hn.weaken.weaken.weaken hδ.weaken.weaken.weaken hT.weaken.weaken.weaken
      (hH.weaken.weaken.weaken.app Poly.var) h.weaken
  have b := periodDotProduct_poly hn.weaken.weaken hδ.weaken.weaken hT.weaken.weaken l applied
  exact (writtenPeriodTrace_poly hT.weaken.weaken b).rat_div hn.toPoly.weaken.weaken.rat_natCast

theorem writtenDegreePoint_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {H : ∀ i, WrittenCovariance (n := n i) (r := δ i)}
    {Y : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hH : Poly Γ H) (hY : Poly Γ Y) :
    Poly Γ fun i => writtenDegreePoint (T i) (H i) (Y i) := by
  let rank i := finrank ℤ (Y i) / n i
  have hR : Poly Γ rank := hY.un_zrank.toPoly.nat_div hn.toPoly
  have rankU : PolyU Γ rank := PolyU.of_bd hR (hY.un_zrank.bd.of_le fun _ => Nat.div_le_self ..)
  have d := writtenSaturatedGram_poly hn hδ hT hH hY
  have gram := Poly.det (Poly.const (1 : ℚ)) d
  have disc := (writtenPeriodDiscriminant_poly hn hT).rat_abs
  have norm := disc.rat_div (hn.toPoly.rat_natCast.rat_pow hn)
  exact hR.mk (gram.rat_div (norm.rat_pow rankU))

end PrimeFiltration.OneField
