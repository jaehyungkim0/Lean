import PrimeFiltration.SmoothTotientImprovementDraw
import PrimeFiltration.PeriodImprovementDrawCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square Matrix OneField

theorem smoothImprovementDrawOutput_poly {Γ : Ctx} {p n r u D : Γ.ι → ℕ}
    {R : Γ.ι → ℚ} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {Z : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {L : ∀ i, Fin (u i) → Fin (u i) → Fin (r i) → ℚ}
    {cap : ∀ i, WrittenCovariance (n := n i) (r := u i)}
    {χ axis : ∀ i, Fin (r i) → Fin (n i) → ℚ} {y : ∀ i, Fin (D i) → ℤ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hr : PolyU Γ r) (hu : PolyU Γ u) (hD : PolyU Γ D)
    (hR : Poly Γ R) (hT : Poly Γ T) (hZ : Poly Γ Z) (hL : Poly Γ L) (hcap : Poly Γ cap)
    (hχ : Poly Γ χ) (haxis : Poly Γ axis) (hy : Poly Γ y) :
    Poly Γ fun i => smoothImprovementDrawOutput (p i) (R i) (T i) (Z i) (L i) (cap i) (χ i) (axis i) (y i) := by
  classical
  have answer := tableLatticeAnswer_poly hn hr hD hT hZ hy
  have red := writtenImprovementReduction_poly hp hn hr hR hT hχ haxis answer
  have zero : Poly Γ fun i => (0 : Fin (r i) → Fin (n i) → ℚ) :=
    Poly.lam (PolyEnum.fin hr) (Poly.lam (PolyEnum.fin hn).weaken (Poly.const 0))
  exact Poly.ite' (periodRoundingAccept_poly hn hr hu hT hL hcap zero red.snd.fst) red.some Poly.none


variable {Γ : Ctx} {p Θ n δ g j : Γ.ι → ℕ}

private noncomputable abbrev upperWidth (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

set_option maxHeartbeats 1300000 in
theorem smoothImprovementDraw_feas (cs : ℕ)
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {s : Γ.ι → ℚ}
    {q G : ∀ i, WrittenCovariance (n := n i) (r := upperWidth (δ := δ) (g := g) (j := j) i)}
    {χ : ∀ i, Fin (upperWidth (δ := δ) (g := g) (j := j) i) → Fin (n i) → ℚ}
    (hp : Poly Γ p) (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hg' : Poly Γ g) (hj : PolyU Γ j) (roomBound : PBd Γ fun i => room (δ i) (2*j i))
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hs : Poly Γ s)
    (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) :
    Feas Γ (fun _ => baseAns cs) fun i => smoothImprovementDraw (p i) (Θ i) (T i) (one i) (x i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i)))) (s i) (q i) (G i) (χ i) := by
  have h2j : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let upper := Flags.power hδ hg' h2j.toPoly roomBound fun _ => le_rfl
  let lower := Flags.power hδ hg' hj.toPoly roomBound fun _ => by omega
  have hr := upper.enum.enumCard
  have hu := lower.enum.enumCard
  have D := primePowerSharpRows_poly hn hT
  have W := tableWrittenWeylLattice_poly hn hδ upper hT ho hx
  have Z := writtenSharpLatticeBasis_poly hn hr (writtenSharpLatticeRows_poly hn hr hT D W)
  have H := tableWrittenWeylMetric_poly hn hδ lower hT ho hx.snd
  have clear := hn.toPoly.nat_mul (hp.nat_pow (Poly.un_const 2))
  have shear := tableWrittenShear_poly hn hr clear hT ho hq hG hχ
  have ins : Poly Γ fun i => smoothImprovementQuery (p i) (T i) (one i) (x i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (q i) (G i) (χ i) := by
    have zero : Poly Γ fun i => (0 : Fin (upperWidth (δ := δ) (g := g) (j := j) i) → Fin (n i) → ℚ) :=
      Poly.lam (PolyEnum.fin hr) (Poly.lam (PolyEnum.fin hn).weaken (Poly.const 0))
    exact primePowerLatticeSampler_poly hn hr (hr.un_mul hn) clear hT Z shear.fst shear.snd.fst
      zero (Poly.const true)
  have scale : Poly Γ fun i => (Θ i : ℚ) * periodQuadricRoot (Θ i) (s i) := by
    have mass := hs.rat_div (hΘ.rat_natCast.rat_pow (Poly.un_const 22))
    exact hΘ.rat_natCast.rat_mul (Poly.rootAbove (hΘ.rat_natCast.rat_mul mass) (Poly.un_const 2) (Poly.const 1))
  have cap := periodRationalFormScale_poly hn hu H scale
  have L := rationalTableauFlagLift_poly hg hδ hg' hj roomBound
  have R : Poly Γ fun i => ((Θ i^11 : ℕ) : ℚ) := (hΘ.nat_pow (Poly.un_const 11)).rat_natCast
  unfold smoothImprovementDraw
  exact (Feas.sample (cs := cs) ins).bind (Feas.step [] (smoothImprovementDrawOutput_poly (hn.toPoly.nat_mul hp).weaken
    hn.weaken hr.weaken hu.weaken (hr.un_mul hn).weaken R.weaken hT.weaken Z.weaken L.weaken
    cap.weaken hχ.weaken shear.snd.snd.weaken Poly.var))

end PrimeFiltration
