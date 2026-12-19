import PrimeFiltration.SmoothTotientImprovementComplete
import PrimeFiltration.SmoothTotientImprovementSearchCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square Matrix OneField

variable {Γ : Ctx} {p Θ n δ g j : Γ.ι → ℕ}

private noncomputable abbrev width (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

set_option maxHeartbeats 2100000 in
theorem smoothImprovementComplete_feas (cs power : ℕ) [Part3.Apps] [Pow2Rule]
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) {attempts : Γ.ι → ℕ} 
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {a₀ s : Γ.ι → ℚ}
    {q G : ∀ i, WrittenCovariance (n := n i) (r := width (δ := δ) (g := g) (j := j) i)}
    {χ : ∀ i, Fin (width (δ := δ) (g := g) (j := j) i) → Fin (n i) → ℚ}
    (hN : PolyU Γ attempts) (hp : Poly Γ p) (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hg' : Poly Γ g) (hj : PolyU Γ j) (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (ht : Poly Γ table) (ho : Poly Γ one) (hx : Poly Γ x) (ha₀ : Poly Γ a₀) (hs : Poly Γ s)
    (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
      smoothImprovementComplete (hg i) (attempts i) (p i) (Θ i) (table i) (one i) (x i)
        (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
        (Enumeration.equiv (SST (j i • ω (δ i) (g i))))
        (a₀ i) (s i) (q i) (G i) (χ i) := by
  let ν i := (2*j i) • ω (δ i) (g i)
  let e i := Enumeration.equiv (SST (ν i))
  let f i := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
  let r i := Enumeration.card (SST (ν i))
  let W i := tableWrittenWeylLattice (table i) (one i) (x i) (ν i) (e i)
  let X i := writtenLatticeCarrier (W i)
  let run i := smoothImprovementSearch (hg := hg i) (attempts i) (p i) (Θ i) (table i) (one i) (x i) (e i) (f i)
    (a₀ i) (s i) (periodQuadricMass (Θ i) (s i)) (W i).2 (q i) (G i) (χ i) (X i)
  let ans i := (baseAns cs).add (writtenPlaneAnswers (n i) power)
  have h2j : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have room₀ : PBd Γ fun i => room (δ i) (2*j i) := roomBound.of_le fun i => room_mono (δ i) (by omega)
  have frame := Flags.power hδ hg' h2j.toPoly room₀ (fun _ => le_rfl)
  have hr : PolyU Γ r := frame.enum.enumCard
  have w : Poly Γ W := tableWrittenWeylLattice_poly hn hδ frame ht ho hx
  have base : Poly Γ X := writtenLatticeCarrier_poly hn hr w
  have mass : Poly Γ fun i => periodQuadricMass (Θ i) (s i) :=
    hs.rat_div (hΘ.rat_natCast.rat_pow (Poly.un_const 22))
  have search : Feas Γ ans run := smoothImprovementSearch_feas cs power hg hN hp hΘ hn hδ hg' hj roomBound
    ht ho hx ha₀ hs mass w.snd hq hG hχ base (fun i => writtenLatticeCarrier_fg (W i))
  let Δ := Γ.ext (fun i => WrittenImprovementResult (n i) (r i))
    (fun i a => (run i).Out (ans i) (some a))
  let right := Δ.ext (fun i => Fin (r i.1) → Fin (n i.1) → ℚ)
    (fun i y => i.2.1 = Sum.inr y)
  have recovered : Poly right fun i => tableImprovementFlag (hg i.1.1)
      (table i.1.1) (x i.1.1) (e i.1.1) i.2.1 :=
    tableImprovementFlag_poly (Γ := right) (fun i => hg i.1.1) hn.weaken.weaken hδ.weaken.weaken
      hg'.weaken.weaken hj.weaken.weaken room₀.weaken.weaken ht.weaken.weaken hx.weaken.weaken Poly.var
  unfold smoothImprovementComplete
  apply search.andThen
  apply Feas.step []
  have result : Poly Δ fun i => i.2.1 := Poly.var
  exact ((Poly.sumCases (f := fun _ c => Sum.inl c) (g := fun (i : Δ.ι) y =>
      Sum.inr (tableImprovementFlag (hg i.1) (table i.1) (x i.1) (e i.1) y))
      result Poly.var.inl recovered.inr).congr fun i => by cases i.2.1 <;> rfl).some

end PrimeFiltration
