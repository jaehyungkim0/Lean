import PrimeFiltration.SmoothTotientImprovementRound
import PrimeFiltration.SmoothTotientImprovementCompleteCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square Matrix OneField

variable {Γ : Ctx} {p N Θ n δ g j : Γ.ι → ℕ} [∀ i, NeZero (p i)] {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}

private noncomputable abbrev width (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

private noncomputable abbrev partWidth (i : Γ.ι) (a : AlphaEven (hg i) (2*j i)) :=
  Enumeration.card (SST a.1.nu)

set_option maxHeartbeats 2200000 in
theorem smoothImprovementRound_feas (cs power : ℕ) [Part3.Apps] [Pow2Rule]
    {D : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℚ} {one : ∀ i, Fin (n i) → ℚ} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {a₀ s : Γ.ι → ℚ}
    {φ G : ∀ i, WrittenCovariance (n := n i) (r := width (δ := δ) (g := g) (j := j) i)}
    {pieces : ∀ i, WrittenTableauMajorants (n i) (partWidth (hg := hg) (j := j) i)}
    {scale : ∀ i, AlphaEven (hg i) (2*j i) → ℚ}
    (hp : Poly Γ p) (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hg' : Poly Γ g) (hj : PolyU Γ j) (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (ht : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (ha₀ : Poly Γ a₀) (hs : Poly Γ s)
    (quadric : Feas Γ (fun _ => baseAns cs) fun i =>
      smoothQuadric (p i) (Θ i) (D i) (T i) (one i) (x i)
        (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
        (Enumeration.equiv (SST (j i • ω (δ i) (g i))))
        (fun a : AlphaEven (hg i) (2*j i) => Enumeration.equiv (SST a.1.nu))
        (φ i) (G i) (s i) (pieces i) (scale i)) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
      smoothImprovementRound (hg := hg i) (p i) (Θ i) (D i) (T i) (one i) (x i)
        (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
        (Enumeration.equiv (SST (j i • ω (δ i) (g i))))
        (fun a : AlphaEven (hg i) (2*j i) => Enumeration.equiv (SST a.1.nu))
        (a₀ i) (s i) (φ i) (G i) (pieces i) (scale i) := by
  let r := width (δ := δ) (g := g) (j := j)
  have hTwoJ : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ r := (Flags.power hδ hg' hTwoJ.toPoly
    (roomBound.of_le fun i => room_mono (δ i) (by omega)) fun _ => le_rfl).enum.enumCard
  have hN := periodImprovementAttempts_poly hr.toPoly hn.toPoly
  let Q i := smoothQuadric (p i) (Θ i) (D i) (T i) (one i) (x i)
    (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
    (Enumeration.equiv (SST (j i • ω (δ i) (g i))))
    (fun a : AlphaEven (hg i) (2*j i) => Enumeration.equiv (SST a.1.nu))
    (φ i) (G i) (s i) (pieces i) (scale i)
  let W i := WrittenCovariance (n := n i) (r := r i)
  let Δ := Γ.ext (fun i => (Fin (r i) → Fin (n i) → ℚ) × W i × W i)
    (fun i a => ((Alg.tries 3 (Q i)).inl (S' := writtenPlaneSig (n i))).Out
      ((baseAns cs).add (writtenPlaneAnswers (n i) power)) (some a))
  unfold smoothImprovementRound
  apply (Feas.inl (Feas.tries (Poly.un_const 3) quadric)).andThen
  exact smoothImprovementComplete_feas (Γ := Δ) cs power (fun i => hg i.1) hN.weaken hp.weaken hΘ.weaken
    hn.weaken hδ.weaken hg'.weaken hj.weaken roomBound.weaken ht.weaken ho.weaken hx.weaken
    ha₀.weaken hs.weaken Poly.var.snd.fst Poly.var.snd.snd Poly.var.fst

end PrimeFiltration
