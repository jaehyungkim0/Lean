import PrimeFiltration.PeriodImprovementPullback

namespace PrimeFiltration.OneField

open QL

set_option maxHeartbeats 1200000 in
theorem writtenImprovementMajorant_poly {Γ : Ctx} {Θ n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {a₀ s : Γ.ι → ℚ} {q G : ∀ i, WrittenCovariance (n := n i) (r := r i)}
    {χ : ∀ i, Fin (r i) → Fin (n i) → ℚ} {S : ∀ i, WrittenImprovementSample (n i) (r i)}
    {H : ∀ i, Matrix (Fin 2) (Fin 2) (Fin (n i) → ℚ)}
    (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T)
    (ha₀ : Poly Γ a₀) (hs : Poly Γ s) (hq : Poly Γ q) (hG : Poly Γ G)
    (hχ : Poly Γ χ) (hS : Poly Γ S) (hH : Poly Γ H) :
    Poly Γ fun i => writtenImprovementMajorant (T i) (Θ i) (a₀ i) (s i) (q i) (G i)
      (χ i) (S i) (H i) := by
  have R := hΘ.rat_natCast.rat_pow (Poly.un_const 11)
  have a := ((Poly.const (3/2 : ℚ)).rat_mul ha₀).rat_mul (hΘ.rat_natCast.rat_pow (Poly.un_const 4))
  have L := (periodQuadricScales_poly hΘ hs).snd.fst
  have y := (((Poly.const (3 : ℚ)).rat_mul R).rat_mul (hΘ.rat_natCast.rat_pow (Poly.un_const 2))).rat_mul L
  have a3 := (Poly.const (3 : ℚ)).rat_mul a
  have A := periodWrittenFormAdd_poly hn hr hq (writtenPlanePullback_poly hn hr hT hH hS.fst hχ)
  have B := periodRationalFormScale_poly hn hr hG (Poly.const (3 : ℚ))
  have C := periodRationalFormScale_poly hn hr (writtenPeriodSquare_poly hr hT hS.snd.fst) (a3.rat_mul R)
  have D := periodRationalFormScale_poly hn hr (writtenPeriodSquare_poly hr hT hχ) (a3.rat_div R)
  exact A.mk ((periodWrittenFormAdd_poly hn hr (periodWrittenFormAdd_poly hn hr B C) D).mk
    (((Poly.const (3 : ℚ)).rat_mul (hΘ.rat_natCast.rat_mul L)).rat_add (a3.rat_mul y)))

end PrimeFiltration.OneField
