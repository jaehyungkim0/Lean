import PrimeFiltration.TableImprovementOuterBounds
import PrimeFiltration.SmoothTotientImprovementOuter
import PrimeFiltration.SmoothTotientImprovementOuterStateTransition
import PrimeFiltration.SmoothTotientImprovementRoundCost
import PrimeFiltration.PeriodImprovementOuterStepCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square Matrix OneField

variable {Γ : Ctx} {p N Θ n δ g j : Γ.ι → ℕ} [∀ i, NeZero (p i)] {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}

private noncomputable abbrev width (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

private noncomputable abbrev partWidth (i : Γ.ι) (a : AlphaEven (hg i) (2*j i)) :=
  Enumeration.card (SST a.1.nu)

private noncomputable abbrev M (i : Γ.ι) :=
  WrittenNormalizedMajorant (n i) (width (δ := δ) (g := g) (j := j) i)

private noncomputable abbrev top (i : Γ.ι) := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
private noncomputable abbrev low (i : Γ.ι) := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
private noncomputable abbrev part (i : Γ.ι) (a : AlphaEven (hg i) (2*j i)) := Enumeration.equiv (SST a.1.nu)

/-- The certified semantic state together with the exact iterate and
normalization grid of the written outer loop. -/
def SmoothTotientImprovementOuterInvariant (p Θ : ℕ) {n r : ℕ} (table : Fin n → Fin n → Fin n → ℚ)
    (T : WrittenCovariance (n := n) (r := r)) (a₀ target : ℚ)
    (initial : WrittenNormalizedMajorant n r) (Good : WrittenNormalizedMajorant n r → Prop)
    (c : WrittenNormalizedMajorant n r) : Prop :=
  Good c ∧ SmoothTotientImprovementOuterState p Θ table T a₀ ((Θ : ℚ)^22*target) initial c

set_option maxHeartbeats 2400000 in
theorem smoothImprovementOuter_feas_of (cs power : ℕ) [Part3.Apps] [Pow2Rule]
    {attempts : Γ.ι → ℕ}
    {D : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℚ}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {a₀ target : Γ.ι → ℚ} {initial : ∀ i, M (n := n) (δ := δ) (g := g) (j := j) i}
    {pieces : ∀ i, WrittenTableauMajorants (n i) (partWidth (hg := hg) (j := j) i)}
    {scale : ∀ i, AlphaEven (hg i) (2*j i) → ℚ}
    (hAttempts : PolyU Γ attempts) (hp : Poly Γ p) (hΘ : Poly Γ Θ) (hn : PolyU Γ n)
    (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (htable : Poly Γ table) (ho : Poly Γ one) (hx : Poly Γ x) (ha₀ : Poly Γ a₀) (hTarget : Poly Γ target)
    (hInit : Poly Γ initial) (two : ∀ i, 2 ≤ Θ i) (tpos : ∀ i, 0 < target i)
    (Good : ∀ i, M (n := n) (δ := δ) (g := g) (j := j) i → Prop)
    (init : ∀ i, Good i (initial i)) (ipos : ∀ i, 0 ≤ (initial i).2.2)
    (height : ∀ i c, Good i c → c.2.2 ≤ (initial i).2.2 →
      let W := tableWrittenWeylLattice (table i) (one i) (x i) ((2*j i) • ω (δ i) (g i)) (top i)
      let b := tableImprovementEntryBound (table i) (one i)
        (((initial i).2.2 * width (δ := δ) (g := g) (j := j) i : ℚ) • W.2)
      (∀ a b' t, (c.1 a b' t).den ≤ writtenImprovementIntegralDenom W ∧ |c.1 a b' t| ≤ b) ∧
        (∀ a b' t, |c.2.1 a b' t| ≤ b))
    (sound : ∀ i c, Good i c → ¬c.2.2 ≤ (Θ i : ℚ)^22*target i →
      ∀ v, (smoothImprovementRound (p i) (Θ i) (D i) (table i) (one i) (x i) (top i) (low i)
        (part (hg := hg) i) (a₀ i) c.2.2 c.1 c.2.1 (pieces i) (scale i)).Out
          ((baseAns cs).add (writtenPlaneAnswers (n i) power)) (some (.inl v)) → Good i v)
    (quadric :
      let B := Γ.ext (M (n := n) (δ := δ) (g := g) (j := j)) fun i c =>
        let W := tableWrittenWeylLattice (table i) (one i) (x i) ((2*j i) • ω (δ i) (g i)) (top i)
        SmoothTotientImprovementOuterInvariant (n i * p i) (Θ i) (table i) W.2 (a₀ i) (target i) (initial i) (Good i) c
      let Δ := B.sub fun q => ¬q.2.1.2.2 ≤ (Θ q.1 : ℚ)^22*target q.1
      Feas Δ (fun _ => baseAns cs) fun q =>
        smoothQuadric (p q.1.1) (Θ q.1.1) (D q.1.1) (table q.1.1) (one q.1.1) (x q.1.1) (top q.1.1) (low q.1.1)
          (part (hg := hg) q.1.1) q.1.2.1.1 q.1.2.1.2.1 q.1.2.1.2.2 (pieces q.1.1) (scale q.1.1)) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
      smoothImprovementOuter (p i) (Θ i) (attempts i) (D i) (table i) (one i) (x i)
        (top i) (low i) (part (hg := hg) i) (a₀ i) (target i) (initial i) (pieces i) (scale i) := by
  let r := width (δ := δ) (g := g) (j := j)
  let W i := tableWrittenWeylLattice (table i) (one i) (x i) ((2*j i) • ω (δ i) (g i)) (top i)
  let stop i := (Θ i : ℚ)^22*target i
  let I i := SmoothTotientImprovementOuterInvariant (n i * p i) (Θ i) (table i) (W i).2 (a₀ i) (target i) (initial i) (Good i)
  let round i (c : M (n := n) (δ := δ) (g := g) (j := j) i) :=
    smoothImprovementRound (p i) (Θ i) (D i) (table i) (one i) (x i) (top i) (low i) (part (hg := hg) i)
      (a₀ i) c.2.2 c.1 c.2.1 (pieces i) (scale i)
  let step i := writtenImprovementOuterStep (Θ i) (target i) (round i)
  let measure i (c : M (n := n) (δ := δ) (g := g) (j := j) i) := periodImprovementScaleMeasure c.2.2 (stop i)
  let B := Γ.ext _ I
  let Δ := B.sub fun q => ¬q.2.1.2.2 ≤ stop q.1
  let widthFrame := Flags.power hδ hg' ((Poly.un_const 2).un_mul hj).toPoly
    (roomBound.of_le fun i => room_mono (δ i) (by omega)) fun _ => le_rfl
  have hr : PolyU Γ r := widthFrame.enum.enumCard
  have hW := tableWrittenWeylLattice_poly hn hδ widthFrame htable ho hx
  have hs : Poly Γ stop := (hΘ.rat_natCast.rat_pow (Poly.un_const 22)).rat_mul hTarget
  have hcap := periodRationalFormScale_poly hn hr hW.snd (hInit.snd.snd.rat_mul hr.toPoly.rat_natCast)
  have hbound := tableImprovementEntryBound_poly hn htable ho hcap
  have hDen := writtenImprovementIntegralDenom_poly hn hr hW
  unfold smoothImprovementOuter
  apply periodBoundedRankDescent_feas (step := step) I measure hAttempts hInit
  · apply writtenImprovementOuterStep_feas hΘ.weaken hTarget.weaken Poly.var
    have state : Poly B fun q => q.2.1 := Poly.var
    have hScale : Poly Δ fun q => q.1.2.1.2.2 := state.snd.snd.weakenSub
    exact smoothImprovementRound_feas (Γ := Δ) cs power hp.weaken.weakenSub hΘ.weaken.weakenSub
      hn.weaken.weakenSub hδ.weaken.weakenSub hg'.weaken.weakenSub hj.weaken.weakenSub
      roomBound.weaken.weakenSub htable.weaken.weakenSub ho.weaken.weakenSub hx.weaken.weakenSub ha₀.weaken.weakenSub
      hScale quadric
  · refine (smoothTotientImprovementOuterState_small hn hr (hn.toPoly.nat_mul hp) hΘ htable hW.snd ha₀ hs hInit hDen hbound).mono ?_
    intro i c hc
    exact ⟨hc.2, height i c hc.1 (hc.2.scale_le (by have := two i; omega) (ipos i))⟩
  · exact (periodImprovementScaleMeasure_poly hInit.snd.snd hs).bd
  · exact fun i => ⟨init i, Or.inl rfl⟩
  · intro i c v hc out
    obtain ⟨above, run⟩ := writtenImprovementOuterStep_round_out (Θ i) (target i) (round i) _ out
    have grid := smoothImprovementOuterStep_next (p i) (Θ i) (D i) (table i) (one i) (x i)
      (top i) (low i) (part (hg := hg) i) (a₀ i) (target i) (pieces i) (scale i) _ out
    have sp : 0 < stop i := by
      unfold stop
      have : (0 : ℚ) < Θ i := by exact_mod_cast (show 0 < Θ i by have := two i; omega)
      exact mul_pos (pow_pos this _) (tpos i)
    have decrease : measure i v < measure i c := by
      dsimp only [measure]
      rw [grid.1]
      exact periodImprovementScaleMeasure_lt sp (lt_of_not_ge above) (two i)
    exact ⟨⟨sound i c hc.1 above v run, hc.2.next decrease grid.1 grid.2⟩, decrease⟩

end PrimeFiltration
