import PrimeFiltration.PeriodSquareProgram
import PrimeFiltration.PeriodSquareGridCost
import PrimeFiltration.PeriodSquareTrialCost
import PrimeFiltration.PeriodFilteredRoundingBudget

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module NumberField

variable {Γ : Ctx} {p n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
  (K : Γ.ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
  [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
  {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)}
  {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}

private abbrev shapeIndex (i : Γ.ι) := Path (ν i) (ν i)
private noncomputable abbrev shapeRank (i : Γ.ι) (a : shapeIndex (ν := ν) i) :=
  Enumeration.card (SST a.shape)
private noncomputable abbrev fullRank (i : Γ.ι) := Enumeration.card (SST (ν i))

set_option maxHeartbeats 600000 in
/-- The written square-root path loop is polynomial in the
given written data and tableau enumeration room. The fixed grids bound
every reachable rounding state. -/
theorem writtenSquareLoop_feas (cs : ℕ)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i t, (A i t).card = finrank (F i) (K i))
    (U : ∀ i, LatData (F i) (Fin (δ i)))
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {X : ∀ i, Matrix (Fin (fullRank (ν := ν) i))
      (Fin (fullRank (ν := ν) i)) (Fin (n i) → ℚ)}
    {G : ∀ i, WrittenSquareMajorants (n i) (shapeRank (ν := ν) i)}
    {ρ : ∀ i, shapeIndex (ν := ν) i → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hν : Poly Γ ν)
    (roomBound : PBd Γ fun i => room (δ i) (2*(ν i).cols))
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hX : Poly Γ X)
    (hG : Poly Γ G) (hρ : Poly Γ ρ) :
    Feas Γ (fun _ => baseAns cs) fun i => filteredRoundingLoop
      (writtenSquareTrial (p i) (writeCells (A i)) (x i) (Enumeration.equiv (SST (ν i)))
        (fun a => Enumeration.equiv (SST a.shape)) (X i) (G i) (ρ i))
      (Finset.univ : Finset (Path (ν i) (ν i))).sort (fun _ _ _ => 0) := by
  let α := shapeIndex (ν := ν)
  let s := shapeRank (ν := ν)
  let r := fullRank (ν := ν)
  let Δ := Γ.all α
  let V i := WrittenSquareFunctionals (n i) (s i)
  let e i := Enumeration.equiv (SST (ν i))
  let f (i : Γ.ι) (a : α i) := Enumeration.equiv (SST a.shape)
  let trial i := writtenSquareTrial (p i) (writeCells (A i)) (x i)
    (e i) (f i) (X i) (G i) (ρ i)
  let B (i : Γ.ι) : Finset (α i) := Finset.univ
  let grid (i : Γ.ι) (a : α i) := writtenSquareGrid (p i) (writeCells (A i)) (x i) (e i) (f i) (ρ i) a
  let L i a := rationalSquareRoundingTheta a (e i) (f i a)
  let P i a := rationalSquareRoundingComp a (e i) (f i a)
  let H i := filteredRoundingEnvelope (B i) (X i) (L i) (P i) (fun a => (grid i a).2)
  let den i a := (grid i a).1
  let lst i := (B i).sort
  let Good (i : Γ.ι) (pre : List (α i)) (χ : V i) := FilteredRoundingGrid (H i) (den i) pre.length χ
  let family := Maps.Family.path hν roomBound
  have ha : PolyEnum Γ α := family.base.path
  have hr : PolyU Γ r := family.base.enum.enumCard
  have hB : Poly Γ B := Poly.finset_univ ha
  let child := family.shape
  have hs : PolyU Δ fun q => s q.1 q.2.1 := child.enum.enumCard
  have maps := rationalSquareRoundingMaps_poly hν roomBound
  have hgrid := writtenSquareGrid_poly (cells := fun i => writeCells (A i)) (x := x)
    (ρ := ρ) hp hn hδ hν roomBound hCells hx hρ
  have hL : Poly Γ L := Poly.lam (f := L) ha maps.snd.fst
  have hP : Poly Γ P := Poly.lam (f := P) ha maps.snd.snd
  have hErr := Poly.lam (f := fun i a => (grid i a).2) ha hgrid.snd
  have hH : Poly Γ H := filteredRoundingEnvelope_poly ha hr hs hB hX hL hP hErr
  have order : Poly (Γ.all fun i => α i × α i) fun q => q.2.1.1 ≤ q.2.1.2 :=
    Poly.path_le hν.weaken Poly.var.fst Poly.var.snd
  have hList : Poly Γ lst := hB.finset_sort order
  have cap : Poly Γ fun i => (4*(H i)^6)^((lst i).length) :=
    ((Poly.const (4 : ℚ)).rat_mul (hH.rat_pow (Poly.un_const 6))).rat_pow hList.un_length
  have hDen : Poly Δ fun q => den q.1 q.2.1 := hgrid.fst
  have hDenPos (i : Γ.ι) (a : α i) : 0 < den i a :=
    writtenSquareGrid_pos (p i) (writeCells (A i)) (x i) (e i) (f i) (ρ i) a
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
    have cert := writtenSquareTrial_grid (hz i) (pres i) (size i)
      (x i) (U i) (e i) (f i) (X i) (G i) (ρ i) a χ (baseAns cs) opt out y get
    obtain ⟨hH₀,hr₀,hB₀,hs₀,hX₀,hL₀,hP₀,hErr₀⟩ :=
      filteredRoundingEnvelope_spec (B i) (X i) (L i) (P i) (fun b => (grid i b).2)
    change FilteredRoundingGrid (H i) (den i) (pre ++ [a]).length _
    rw [List.length_append, List.length_singleton]
    exact filteredRoundingGrid_update (B i) (X i) (L i) (P i) a y hH₀ hr₀ hB₀ hs₀ hX₀ hL₀ hP₀ prev
      (fun k t => (cert k t).1) (fun k t => (cert k t).2.trans (hErr₀ a))
  · let Ω := Γ.ext (fun i => α i × V i)
      (fun i q => ∃ pre post, lst i = pre ++ q.1 :: post ∧ Good i pre q.2)
    exact writtenSquareTrial_feas (Γ := Ω) cs hp.weaken hn.weaken
      hδ.weaken hν.weaken roomBound.weaken hCells.weaken hx.weaken hX.weaken
      hG.weaken hρ.weaken Poly.var.fst Poly.var.snd

end PrimeFiltration.OneField
