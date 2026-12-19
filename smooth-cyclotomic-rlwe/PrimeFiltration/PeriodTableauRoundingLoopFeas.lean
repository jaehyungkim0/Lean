import PrimeFiltration.PeriodTableauRoundingLoop
import PrimeFiltration.PeriodTableauRoundingGridCost
import PrimeFiltration.PeriodTableauRoundingTrialCost
import PrimeFiltration.PeriodFilteredRoundingBudget

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module NumberField

variable {Γ : Ctx} {p n δ g j : Γ.ι → ℕ} {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}
  (K : Γ.ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
  [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
  {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
  {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
  [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

private abbrev shapeIndex (i : Γ.ι) := AlphaEven (hg i) (2*j i)
private noncomputable abbrev shapeRank (i : Γ.ι) (a : shapeIndex (j := j) (hg := hg) i) :=
  Enumeration.card (SST a.1.nu)
private noncomputable abbrev fullRank (i : Γ.ι) := Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

set_option maxHeartbeats 600000 in
/-- The complete written tableau rounding loop is polynomial in the
given written data and tableau enumeration room. No state-size assumption
is required: the fixed grid bounds every reachable successful state. -/
theorem writtenTableauRoundingLoop_feas (cs : ℕ)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i t, (A i t).card = finrank (F i) (K i))
    (U : ∀ i, LatData (F i) (Fin (δ i))) (hjMin : ∀ i, 2 ≤ j i)
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {B : ∀ i, Finset (shapeIndex (j := j) (hg := hg) i)}
    {X : ∀ i, Matrix (Fin (fullRank (δ := δ) (g := g) (j := j) i))
      (Fin (fullRank (δ := δ) (g := g) (j := j) i)) (Fin (n i) → ℚ)}
    {G : ∀ i, WrittenTableauMajorants (n i) (shapeRank (j := j) (hg := hg) i)}
    {ρ : ∀ i, shapeIndex (j := j) (hg := hg) i → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hB : Poly Γ B) (hX : Poly Γ X)
    (hG : Poly Γ G) (hρ : Poly Γ ρ) :
    Feas Γ (fun _ => baseAns cs) fun i => writtenTableauRoundingLoop (p i) (writeCells (A i)) (x i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (fun a => Enumeration.equiv (SST a.1.nu))
      (B i) (X i) (G i) (ρ i) := by
  let α := shapeIndex (j := j) (hg := hg)
  let s := shapeRank (j := j) (hg := hg)
  let r := fullRank (δ := δ) (g := g) (j := j)
  let Δ := Γ.all α
  let V i := WrittenTableauFunctionals (n i) (s i)
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f (i : Γ.ι) (a : α i) := Enumeration.equiv (SST a.1.nu)
  let trial i := writtenTableauRoundingTrial (p i) (writeCells (A i)) (x i)
    (e i) (f i) (B i) (X i) (G i) (ρ i)
  let grid (i : Γ.ι) (a : α i) := writtenTableauRoundingGrid (p i) (writeCells (A i)) (x i) (e i) (f i) (ρ i) a
  let L i a := rationalTableauRoundingTheta a (e i) (f i a)
  let P i a := rationalTableauRoundingComp a (e i) (f i a)
  let H i := filteredRoundingEnvelope (B i) (X i) (L i) (P i) (fun a => (grid i a).2)
  let den i a := (grid i a).1
  let lst i := (B i).sort
  let Good (i : Γ.ι) (pre : List (α i)) (χ : V i) := FilteredRoundingGrid (H i) (den i) pre.length χ
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have ha : PolyEnum Γ α := PolyEnum.alphaEven (hg := hg) hδ hg' hm roomBound
  have hr : PolyU Γ r :=
    (Flags.power hδ hg' hm.toPoly (roomBound.of_le fun i => room_mono (δ i) (by omega)) (fun _ => le_rfl)).enum.enumCard
  let child := Flags.nu (hg := fun q : Δ.ι => hg q.1) hg'.weaken hm.weaken roomBound.weaken
    (show Poly Δ fun q => q.2.1.1 from Poly.var.val)
  have hs : PolyU Δ fun q => s q.1 q.2.1 := child.enum.enumCard
  have maps := rationalTableauRoundingMaps_poly hg hδ hg' hj roomBound
  have hgrid := writtenTableauRoundingGrid_poly (cells := fun i => writeCells (A i)) (x := x)
    (ρ := ρ) hg hp hn hδ hg' hj roomBound hCells hx hρ
  have hL : Poly Γ L := Poly.lam (f := L) ha maps.snd.fst
  have hP : Poly Γ P := Poly.lam (f := P) ha maps.snd.snd
  have hErr := Poly.lam (f := fun i a => (grid i a).2) ha hgrid.snd
  have hH : Poly Γ H := filteredRoundingEnvelope_poly ha hr hs hB hX hL hP hErr
  have order : Poly (Γ.all fun i => α i × α i) fun q => q.2.1.1 ≤ q.2.1.2 :=
    (((PolyLe.alphaEven (hg := hg) hδ hg' hm roomBound).weaken.app Poly.var.fst).app Poly.var.snd)
  have hList : Poly Γ lst := hB.finset_sort order
  have cap : Poly Γ fun i => (4*(H i)^6)^((lst i).length) :=
    ((Poly.const (4 : ℚ)).rat_mul (hH.rat_pow (Poly.un_const 6))).rat_pow hList.un_length
  have hDen : Poly Δ fun q => den q.1 q.2.1 := hgrid.fst
  have hDenPos (i : Γ.ι) (a : α i) : 0 < den i a :=
    writtenTableauRoundingGrid_pos (p i) (writeCells (A i)) (x i) (e i) (f i) (ρ i) a
  have bound := filteredRoundingState_small (Γ := Γ) (α := α) (n := n) (s := s)
    (d := den) (M := fun i => (4*(H i)^6)^((lst i).length)) ha hn hs hDen cap hDenPos
  have small : Small Γ V fun i χ => ∃ pre post, lst i = pre ++ post ∧ Good i pre χ :=
    bound.mono (fun i χ ⟨pre,post,split,good⟩ => by
      have less : pre.length ≤ (lst i).length := by rw [split, List.length_append]; omega
      exact filteredRoundingGrid_mono (filteredRoundingEnvelope_spec (B i) (X i) (L i) (P i)
        (fun a => (grid i a).2)).1 less good)
  have init : Poly Γ fun i => (fun (_ : α i) _ _ => (0 : ℚ) : V i) :=
    Poly.lam ha (Poly.lam (PolyEnum.fin hs)
      (Poly.lam (PolyEnum.fin hn).weaken.weaken (Poly.const 0)))
  change Feas Γ (fun _ => baseAns cs) fun i => filteredRoundingLoop (trial i) (lst i) (fun _ _ _ => 0)
  refine filteredRoundingLoop_feas_of_small cs hList init Good (fun i => filteredRoundingGrid_zero _ _) ?_
    small ?_
  · intro i pre a post χ _split prev opt out y get
    have cert := writtenTableauRoundingTrial_grid (hz i) (pres i) (size i)
      (x i) (U i) (hjMin i) (e i) (f i) (B i) (X i) (G i) (ρ i) a χ (baseAns cs) opt out y get
    obtain ⟨hH₀,hr₀,hB₀,hs₀,hX₀,hL₀,hP₀,hErr₀⟩ :=
      filteredRoundingEnvelope_spec (B i) (X i) (L i) (P i) (fun b => (grid i b).2)
    change FilteredRoundingGrid (H i) (den i) (pre ++ [a]).length _
    rw [List.length_append, List.length_singleton]
    exact filteredRoundingGrid_update (B i) (X i) (L i) (P i) a y hH₀ hr₀ hB₀ hs₀ hX₀ hL₀ hP₀ prev
      (fun k t => (cert k t).1) (fun k t => (cert k t).2.trans (hErr₀ a))
  · let Ω := Γ.ext (fun i => α i × V i)
      (fun i q => ∃ pre post, lst i = pre ++ q.1 :: post ∧ Good i pre q.2)
    exact writtenTableauRoundingTrial_feas (Γ := Ω) (hg := fun q => hg q.1) cs hp.weaken hn.weaken
      hδ.weaken hg'.weaken hj.weaken roomBound.weaken hCells.weaken hx.weaken hB.weaken hX.weaken
      hG.weaken hρ.weaken Poly.var.fst Poly.var.snd

end PrimeFiltration.OneField
