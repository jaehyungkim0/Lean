/- Bound-cost argument adapted from Anthropic, PBC, QL.P01.Counts.Elementary.Numbers.
   Released under the Apache 2.0 license. -/
import PrimeFiltration.PeriodPolygonBound

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot Real

set_option maxHeartbeats 2400000 in
theorem periodPolygonBound_poly {Γ : Ctx} {n N δ M g m : Γ.ι → ℕ}
    {Θ a : Γ.ι → ℚ} {P : Γ.ι → List (ℕ × ℚ)}
    (hn : Poly Γ n) (hN : Poly Γ N) (hNB : PBd Γ N) (hδ : PolyU Γ δ) (hM : PolyU Γ M)
    (hΘ : Poly Γ Θ) (hP : Poly Γ P) (ha : Poly Γ a) (ha' : PBdR Γ fun i => a i)
    (hg : Poly Γ g) (hm : PolyU Γ m) (two : ∀ i, 2 ≤ δ i) (pos : ∀ i, 1 ≤ N i)
    (polygon : PBdR Γ fun i => heightAt (n i) (P i) (g i)) :
    Poly Γ fun i => periodPolygonBound (n i) (N i) (δ i) (M i) (Θ i) (P i) (a i) (g i) (m i) := by
  have τ (i) : (1 : ℝ) ≤ 2 * QL.tau (δ i) := by exact_mod_cast (by have := tau_pos (two i); omega)
  have hτ := (PolyA.ofNat 2).mul (.natCast (tau.poly hδ.toPoly))
  have hNN (i) : 1 ≤ N i ∧ 1 ≤ N i := ⟨pos i, pos i⟩
  have hθ := PLog.theta0 hN hN hNN
  have cErr := PBdR.cErr hNB pos hδ.bd hM.bd
  have ratio : PBdR Γ fun i => 1 / (2 * QL.tau (δ i)) := PBdR.one.div fun i => .inr (le_abs.2 (.inl (τ i)))
  have hy : PBdR Γ fun i => periodPolygonExponent (n i) (N i) (δ i) (M i) (Θ i) (P i) (a i) (g i) (m i) := by
    poly [periodPolygonExponent, (Poly.un_tg hδ hg).bd]
  have polygon' := PolyA.heightAt hn hP hg
  have inverse := hτ.inv (fun i => (one_pos.trans_le (τ i)).ne') (PLog.of_one_le hτ fun i => le_abs.2 (.inl (τ i)))
  have theta := (PolyA.theta0 hN hN hNN).log
    (fun i => (Theta0_pos (mod_cast pos i) (mod_cast pos i)).ne') hθ
  have cErr' := ((PolyA.ofNat 4).mul theta).add (((PolyA.natCast (Poly.const Const.Cc)).mul
    ((PolyA.natCast hδ.toPoly).pow (Poly.const (UnaryNumber.mk 2)))).mul (PolyA.one.add (.logNat hM.toPoly)))
  have slope := ((PolyA.one.sub (PolyA.one.div inverse)).mul (.ratCast ha)).mul (.natCast (tg.poly hδ.toPoly hg))
  have hy' : PolyA Γ fun i => QL.app (periodPolygonExponent (n i) (N i) (δ i) (M i) (Θ i) (P i) (a i) (g i) (m i)) :=
    (((((((PolyA.ofNat 2).mul (.natCast hm.toPoly)).mul polygon').add (by poly)).add (by poly)).add cErr').sub
      (by poly)).sub (.ofNat 2)
  exact Poly.simeq hy'.log_exp hy.log_exp

end PrimeFiltration.OneField
