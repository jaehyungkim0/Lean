import PrimeFiltration.PeriodImprovementDraw

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix

variable {Γ : Ctx} {p Θ n δ g j : Γ.ι → ℕ}

private noncomputable abbrev upperWidth (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

set_option maxHeartbeats 1300000 in
theorem writtenImprovementDraw_feas (cs : ℕ)
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) {cells : Γ.ι → List (List ℕ)}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {s : Γ.ι → ℚ}
    {q G : ∀ i, WrittenCovariance (n := n i) (r := upperWidth (δ := δ) (g := g) (j := j) i)}
    {χ : ∀ i, Fin (upperWidth (δ := δ) (g := g) (j := j) i) → Fin (n i) → ℚ}
    (hp : Poly Γ p) (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hg' : Poly Γ g) (hj : PolyU Γ j) (roomBound : PBd Γ fun i => room (δ i) (2*j i))
    (hCells : Poly Γ cells) (hx : Poly Γ x) (hs : Poly Γ s)
    (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) :
    Feas Γ (fun _ => baseAns cs) fun i => writtenImprovementDraw (p i) (Θ i) (cells i) (x i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i)))) (s i) (q i) (G i) (χ i) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let upper := Flags.power hδ hg' hm.toPoly roomBound fun _ => le_rfl
  let lower := Flags.power hδ hg' hj.toPoly roomBound fun _ => by omega
  have hr := upper.enum.enumCard
  have hu := lower.enum.enumCard
  have T := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have D := periodSharpRows_poly hp hn hCells
  have W := writtenWeylLattice_poly hn hδ upper T hx
  have Z := writtenSharpLatticeBasis_poly hn hr (writtenSharpLatticeRows_poly hn hr T D W)
  have H := writtenWeylMetric_poly hn hδ lower T hx.snd
  have scale : Poly Γ fun i => (Θ i : ℚ) * periodQuadricRoot (Θ i) (s i) := by
    have mass := hs.rat_div (hΘ.rat_natCast.rat_pow (Poly.un_const 22))
    exact hΘ.rat_natCast.rat_mul (Poly.rootAbove (hΘ.rat_natCast.rat_mul mass) (Poly.un_const 2) (Poly.const 1))
  have cap := periodRationalFormScale_poly hn hu H scale
  have L := rationalTableauFlagLift_poly hg hδ hg' hj roomBound
  have axis := (writtenImprovementShear_poly hn hr hp T hq hG hχ).snd.snd
  have R : Poly Γ fun i => ((Θ i^11 : ℕ) : ℚ) := (hΘ.nat_pow (Poly.un_const 11)).rat_natCast
  unfold writtenImprovementDraw
  exact (Feas.sample (cs := cs) (writtenImprovementQuery_poly hp hn hδ hg' hj roomBound
    hCells hx hq hG hχ)).bind (Feas.step [] (writtenImprovementDrawOutput_poly hp.weaken
      hn.weaken hr.weaken hu.weaken (hr.un_mul hn).weaken R.weaken T.weaken Z.weaken L.weaken
      cap.weaken hχ.weaken axis.weaken Poly.var))

end PrimeFiltration.OneField
