import PrimeFiltration.PeriodImprovementEndpointTest
import PrimeFiltration.PeriodImprovementEndpointPureCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Maps Module

private noncomputable abbrev width {Γ : Ctx} (δ g j : Γ.ι → ℕ) (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

set_option maxHeartbeats 1100000 in
theorem writtenImprovementEndpointTest_poly {Γ : Ctx} {n δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i))
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {G : ∀ i, WrittenCovariance (n := n i) (r := width δ g j i)}
    {X : ∀ i, Submodule ℤ (Fin (width δ g j i) → Fin (n i) → ℚ)} {x : Γ.ι → ℚ}
    (hT : Poly Γ T) (hG : Poly Γ G) (hX : Poly Γ X) (fg : ∀ i, (X i).FG) (hx : Poly Γ x) :
    Poly Γ fun i => writtenImprovementEndpointTest (hg := hg i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (T i) (G i) (X i) (x i) := by
  classical
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ (width δ g j) :=
    (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base.enum.enumCard
  have row := writtenImprovementLineRow_poly hn hr hX
  have rank := hX.un_zrank.toPoly.eq hn.toPoly
  have pure := writtenEndpointPure_poly hg hn hδ hg' hj roomBound hT row
  have coef := writtenLineCoefficients_poly hn hr hT hX fg row
  have deg := writtenImprovementLineDegree_poly hn hr hT hG coef row hx
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let y i := writtenImprovementLineRow (X i)
  have ok : Poly Γ fun i => finrank ℤ (X i) = n i ∧ writtenEndpointPure (hg := hg i) (e i) (T i) (y i) ∧
      writtenImprovementLineDegree (T i) (G i) (writtenLineCoefficients (T i) (X i) (y i)) (y i) (x i) :=
    (rank.decide.bool_and (pure.decide.bool_and deg.decide)).eq_true.congr_iff
      fun _ => by simp only [Bool.and_eq_true, decide_eq_true_eq, e, y]
  exact Poly.ite' ok row.some Poly.none

end PrimeFiltration.OneField
