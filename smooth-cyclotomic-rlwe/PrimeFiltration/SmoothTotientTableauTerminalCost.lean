import PrimeFiltration.PeriodTableauTerminalDataCost
import PrimeFiltration.SmoothTotientTableauRoundingLoopFeas
import PrimeFiltration.SmoothTotientTableauTerminal
import PrimeFiltration.PeriodTableauTerminalCost

namespace PrimeFiltration
open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module NumberField OneField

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

variable {E : Γ.ι → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, IsTotallyReal (E i)]
  {θ : ∀ i, Basis (Fin (n i)) ℚ (E i)}
  {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
  {one : ∀ i, Fin (n i) → ℚ}
  [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1400000 in
/-- The complete terminal program is polynomial in the written initial
lattice, history, shapes and supplied majorants. -/
theorem smoothTableauTerminalAlg_feas (cs : ℕ)
    (hTable : ∀ i, IsMultiplicationTable (θ i) (T i))
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (E i) (Fin (δ i))) (hjMin : ∀ i, 2 ≤ j i)
    {x : ∀ i, WrittenLattice (n i) (δ i)} {lam₀ : Γ.ι → ℚ}
    {F Ψ K : ∀ i, terminalMatrix (n := n) (δ := δ) (g := g) (j := j) i}
    {hist : ∀ i, List (terminalMatrix (n := n) (δ := δ) (g := g) (j := j) i)}
    {G : ∀ i, WrittenTableauMajorants (n i) (terminalFibre (hg := hg) (j := j) i)}
    {ρ : ∀ i, terminalShape (hg := hg) (j := j) i → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hb : Poly Γ batch) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hLam : Poly Γ lam₀) (hF : Poly Γ F) (hΨ : Poly Γ Ψ) (hK : Poly Γ K)
    (hHist : Poly Γ hist) (hG : Poly Γ G) (hρ : Poly Γ ρ) :
    Feas Γ (fun _ => baseAns cs) fun i => smoothTableauTerminalAlg (p i) (batch i) (T i) (one i) (x i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (fun a => Enumeration.equiv (SST a.1.nu))
      (lam₀ i) (F i) (Ψ i) (K i) (hist i) (G i) (ρ i) := by
  let r := terminalWidth (δ := δ) (g := g) (j := j)
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let P i := rationalTableauProject (hg i) (e i)
  let H i := tableWrittenWeylMetric (T i) (one i) (x i).2 ((2*j i) • ω (δ i) (g i)) (e i)
  let X i := writtenTableauTerminalTarget (P i) (lam₀ i) (H i) (F i) (Ψ i) (K i) (hist i)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let frame := (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base
  have hr : PolyU Γ r := frame.enum.enumCard
  have hP : Poly Γ P := rationalTableauProject_poly hg hδ hg' hj roomBound
  have hH : Poly Γ H := tableWrittenWeylMetric_poly hn hδ frame hT ho hx.snd
  have hX : Poly Γ X := writtenTableauTerminalTarget_poly hn hr hP hLam hH hF hΨ hK hHist
  have hB := writtenTableauHighSet_poly hg hδ hg' hj roomBound
  let α := terminalShape (hg := hg) (j := j)
  let s := terminalFibre (hg := hg) (j := j)
  let f (i : Γ.ι) (a : α i) := Enumeration.equiv (SST a.1.nu)
  let V i := WrittenTableauFunctionals (n i) (s i)
  let run i := smoothTableauRoundingLoop (p i) (T i) (one i) (x i) (e i) (f i)
    (writtenTableauHighSet (hg i) (j i)) (X i) (G i) (ρ i)
  have loop : Feas Γ (fun _ => baseAns cs) run :=
    smoothTableauRoundingLoop_feas (Γ := Γ) (hg := hg) cs hTable hOne U hjMin
      hp hn hδ hg' hj roomBound hT ho hx hB hX hG hρ
  let Δ := Γ.ext (fun i => Option (V i)) fun i => (run i).Out (baseAns cs)
  unfold smoothTableauTerminalAlg
  apply loop.bind
  exact writtenTableauTerminalTail_feas (Γ := Δ) (hg := fun q => hg q.1) cs hn.weaken
    hδ.weaken hg'.weaken hj.weaken roomBound.weaken hb.weaken hF.weaken hΨ.weaken hK.weaken
    hHist.weaken Poly.var

end PrimeFiltration
