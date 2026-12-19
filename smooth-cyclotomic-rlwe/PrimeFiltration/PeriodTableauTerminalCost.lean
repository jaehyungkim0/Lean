import PrimeFiltration.PeriodTableauTerminalDataCost
import PrimeFiltration.PeriodTableauRoundingLoopFeas

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module NumberField

variable {Γ : Ctx} {p n δ g j batch : Γ.ι → ℕ}
  {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}

private abbrev terminalShape (i : Γ.ι) := AlphaEven (hg i) (2*j i)
private noncomputable abbrev terminalWidth (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))
private noncomputable abbrev terminalFibre (i : Γ.ι) (a : terminalShape (hg := hg) (j := j) i) :=
  Enumeration.card (SST a.1.nu)
private noncomputable abbrev terminalMatrix (i : Γ.ι) :=
  Matrix (Fin (terminalWidth (δ := δ) (g := g) (j := j) i))
    (Fin (terminalWidth (δ := δ) (g := g) (j := j) i)) (Fin (n i) → ℚ)

set_option maxHeartbeats 1600000 in
/-- The terminal computation after the rounding loop uses polynomial time
in the written history and the returned functionals. -/
theorem writtenTableauTerminalTail_feas (cs : ℕ)
    {F Ψ K : ∀ i, terminalMatrix (n := n) (δ := δ) (g := g) (j := j) i}
    {hist : ∀ i, List (terminalMatrix (n := n) (δ := δ) (g := g) (j := j) i)}
    {o : ∀ i, Option (WrittenTableauFunctionals (n i) (terminalFibre (hg := hg) (j := j) i))}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hb : Poly Γ batch) (hF : Poly Γ F) (hΨ : Poly Γ Ψ) (hK : Poly Γ K)
    (hHist : Poly Γ hist) (ho : Poly Γ o) :
    Feas Γ (fun _ => baseAns cs) fun i => Alg.step [] (o i |>.map fun χ =>
      let e := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
      let f (a : terminalShape (hg := hg) (j := j) i) := Enumeration.equiv (SST a.1.nu)
      let integral := F i + writtenTableauRounded e f (writtenTableauHighSet (hg i) (j i)) χ
      let Q := (recomputeTableauState (rationalTableauProject (hg i) e) (K i) (hist i)).2
      (integral, ((2 * ((hist i).length * batch i) : ℕ) : ℚ) • Q +
        ((2*terminalWidth (δ := δ) (g := g) (j := j) i : ℕ) : ℚ) • (integral + Ψ i - Q))) := by
  let α := terminalShape (hg := hg) (j := j)
  let s := terminalFibre (hg := hg) (j := j)
  let r := terminalWidth (δ := δ) (g := g) (j := j)
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f (i : Γ.ι) (a : α i) := Enumeration.equiv (SST a.1.nu)
  let L (i : Γ.ι) (a : α i) := rationalTableauRoundingTheta a (e i) (f i a)
  let B i := writtenTableauHighSet (hg i) (j i)
  let P i := rationalTableauProject (hg i) (e i)
  let Q i := (recomputeTableauState (P i) (K i) (hist i)).2
  let V i := WrittenTableauFunctionals (n i) (s i)
  let Δ := Γ.ext V fun i χ => o i = some χ
  let Δ' := Δ.all fun q => α q.1
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ r := (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base.enum.enumCard
  have hP : Poly Γ P := rationalTableauProject_poly hg hδ hg' hj roomBound
  have hQ : Poly Γ Q := (recomputeTableauState_poly (PolyEnum.fin hn) hr hP hK hHist).snd
  have hB : Poly Γ B := writtenTableauHighSet_poly hg hδ hg' hj roomBound
  let child := Flags.nu (hg := fun q : Δ'.ι => hg q.1.1) hg'.weaken.weaken hm.weaken.weaken
    roomBound.weaken.weaken (show Poly Δ' fun q => q.2.1.1 from Poly.var.val)
  have hs : PolyU Δ' fun q => s q.1.1 q.2.1 := child.enum.enumCard
  have maps := rationalTableauRoundingMaps_poly (Γ := Δ) (fun q => hg q.1) hδ.weaken hg'.weaken
    hj.weaken roomBound.weaken
  have hL : Poly Δ' fun q => L q.1.1 q.2.1 := maps.snd.fst
  have allχ : Poly Δ fun q => q.2.1 := Poly.var
  have hχ : Poly Δ' fun q => q.1.2.1 q.2.1 := allχ.weaken.app Poly.var
  have G : Poly Δ fun q => writtenTableauRounded (e q.1) (f q.1) (B q.1) q.2.1 :=
    writtenFilteredRoundedSum_poly (Γ := Δ) (α := fun q => α q.1) (s := fun q => s q.1)
      (L := fun q => L q.1) (B := fun q => B q.1) (χ := fun q => q.2.1)
      hn.weaken hr.weaken hB.weaken hs hL hχ
  have finish := writtenTableauTerminalPair_poly (Γ := Δ) hn.weaken hr.weaken hb.weaken
    hHist.un_length.toPoly.weaken hF.weaken G hΨ.weaken hQ.weaken
  exact Feas.step [] (ho.option_map finish)


variable (K₀ : Γ.ι → Type) [∀ i, Field (K₀ i)] [∀ i, NumberField (K₀ i)]
  [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K₀ i)]
  {ζ : ∀ i, K₀ i} {E : ∀ i, IntermediateField ℚ (K₀ i)} [∀ i, IsTotallyReal (E i)]
  {θ : ∀ i, Basis (Fin (n i)) ℚ (E i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
  [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1400000 in
/-- The complete terminal program is polynomial in the written initial
lattice, history, shapes and supplied majorants. -/
theorem writtenTableauTerminalAlg_feas (cs : ℕ)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (pres : ∀ i, IsPeriodPresentation (ζ i) (E i) (θ i) (A i))
    (size : ∀ i t, (A i t).card = finrank (E i) (K₀ i))
    (U : ∀ i, LatData (E i) (Fin (δ i))) (hjMin : ∀ i, 2 ≤ j i)
    {x : ∀ i, WrittenLattice (n i) (δ i)} {lam₀ : Γ.ι → ℚ}
    {F Ψ K : ∀ i, terminalMatrix (n := n) (δ := δ) (g := g) (j := j) i}
    {hist : ∀ i, List (terminalMatrix (n := n) (δ := δ) (g := g) (j := j) i)}
    {G : ∀ i, WrittenTableauMajorants (n i) (terminalFibre (hg := hg) (j := j) i)}
    {ρ : ∀ i, terminalShape (hg := hg) (j := j) i → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hb : Poly Γ batch) (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x)
    (hLam : Poly Γ lam₀) (hF : Poly Γ F) (hΨ : Poly Γ Ψ) (hK : Poly Γ K)
    (hHist : Poly Γ hist) (hG : Poly Γ G) (hρ : Poly Γ ρ) :
    Feas Γ (fun _ => baseAns cs) fun i => writtenTableauTerminalAlg (p i) (batch i) (writeCells (A i)) (x i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (fun a => Enumeration.equiv (SST a.1.nu))
      (lam₀ i) (F i) (Ψ i) (K i) (hist i) (G i) (ρ i) := by
  let r := terminalWidth (δ := δ) (g := g) (j := j)
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let P i := rationalTableauProject (hg i) (e i)
  let T i := periodMultiplicationTable (p i) (readPeriodCells (n i) (writeCells (A i)))
  let H i := writtenWeylMetric (T i) (x i).2 ((2*j i) • ω (δ i) (g i)) (e i)
  let X i := writtenTableauTerminalTarget (P i) (lam₀ i) (H i) (F i) (Ψ i) (K i) (hist i)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let frame := (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base
  have hr : PolyU Γ r := frame.enum.enumCard
  have hP : Poly Γ P := rationalTableauProject_poly hg hδ hg' hj roomBound
  have hT : Poly Γ T := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have hH : Poly Γ H := writtenWeylMetric_poly hn hδ frame hT hx.snd
  have hX : Poly Γ X := writtenTableauTerminalTarget_poly hn hr hP hLam hH hF hΨ hK hHist
  have hB := writtenTableauHighSet_poly hg hδ hg' hj roomBound
  let α := terminalShape (hg := hg) (j := j)
  let s := terminalFibre (hg := hg) (j := j)
  let f (i : Γ.ι) (a : α i) := Enumeration.equiv (SST a.1.nu)
  let V i := WrittenTableauFunctionals (n i) (s i)
  let run i := writtenTableauRoundingLoop (p i) (writeCells (A i)) (x i) (e i) (f i)
    (writtenTableauHighSet (hg i) (j i)) (X i) (G i) (ρ i)
  have loop : Feas Γ (fun _ => baseAns cs) run :=
    writtenTableauRoundingLoop_feas (Γ := Γ) (hg := hg) K₀ cs hz pres size U hjMin
      hp hn hδ hg' hj roomBound hCells hx hB hX hG hρ
  let Δ := Γ.ext (fun i => Option (V i)) fun i => (run i).Out (baseAns cs)
  unfold writtenTableauTerminalAlg
  apply loop.bind
  exact writtenTableauTerminalTail_feas (Γ := Δ) (hg := fun q => hg q.1) cs hn.weaken
    hδ.weaken hg'.weaken hj.weaken roomBound.weaken hb.weaken hF.weaken hΨ.weaken hK.weaken
    hHist.weaken Poly.var

end PrimeFiltration.OneField
