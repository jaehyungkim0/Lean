import PrimeFiltration.PeriodTableauCoinTrial
import PrimeFiltration.PeriodTableauUniformSketchCost

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField

variable {Γ : Ctx} {p n δ j g : Γ.ι → ℕ} {b : Γ.ι → ℚ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {E : ∀ i, IntermediateField ℚ (K i)}
    {θ : ∀ i, Basis (Fin (n i)) ℚ (E i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {B : ∀ i, Matrix (Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))))
      (Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i))))) (Fin (n i) → ℚ)}

private abbrev batchCount (n δ j g : ℕ) :=
  sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)

set_option maxHeartbeats 1400000 in
theorem tableauCoinOutput_uniform_poly
    {bits : ∀ i, Fin (batchCount (n i) (δ i) (j i) (g i)) →
      Fin (inputFactors (p i) (writeCells (A i)) (B i)).length → Bool}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (E i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (E i) (K i))
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g)
    (hj : PolyU Γ j) (ht : PolyU Γ fun i => tg (δ i) (g i)) (hc : Poly Γ fun i => cLow (δ i))
    (hs : PolyU Γ fun i => batchCount (n i) (δ i) (j i) (g i))
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hb : Poly Γ b) (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hB : Poly Γ B) (hbits : Poly Γ bits) :
    Poly Γ fun i => tableauCoinOutput (p i) (b i) (writeCells (A i)) (x i) (hg i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i)))) (B i) (bits i) := by
  classical
  have highRoom : PBd Γ fun i => room (δ i) (2*j i) :=
    roomBound.of_le fun i => room_mono (δ i) (by omega)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have upper := Flags.power hδ hg' hm.toPoly highRoom fun _ => le_rfl
  have rows := writtenTableauSketch_uniform_poly hz pres size (fun i => (hg i).2.le)
    hp hn hδ hg' hj ht hc hs highRoom hb hCells hx hB hbits
  have pass := writtenTableauAccept_uniform_poly hz pres size hg hp hn hδ hg' hj hs roomBound hb hCells hx hB rows
  have tables := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have cov := periodMeanSq_poly (PolyEnum.fin hn) (PolyEnum.fin upper.enum.enumCard) hs tables rows
  exact Poly.ite' pass cov.some Poly.none

set_option maxHeartbeats 1400000 in
/-- Feasibility of one actual written fair-coin batch at the stated
polynomial room and batch bounds. -/
theorem tableauCoinTrial_uniform_feas (cs : ℕ)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (E i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (E i) (K i))
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g)
    (hj : PolyU Γ j) (ht : PolyU Γ fun i => tg (δ i) (g i)) (hc : Poly Γ fun i => cLow (δ i))
    (hs : PolyU Γ fun i => batchCount (n i) (δ i) (j i) (g i))
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hb : Poly Γ b) (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hB : Poly Γ B) :
    Feas Γ (fun _ => baseAns cs) fun i => tableauCoinTrial (p i) (b i) (writeCells (A i)) (x i) (hg i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i)))) (B i) := by
  let s i := batchCount (n i) (δ i) (j i) (g i)
  let L i := (inputFactors (p i) (writeCells (A i)) (B i)).length
  have highRoom : PBd Γ fun i => room (δ i) (2*j i) :=
    roomBound.of_le fun i => room_mono (δ i) (by omega)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have upper := Flags.power hδ hg' hm.toPoly highRoom fun _ => le_rfl
  have hL : PolyU Γ L := (inputFactors_poly hp hn upper.enum.enumCard hCells hB).un_length
  unfold tableauCoinTrial
  refine (Feas.coins (cs := cs) (hs.un_mul hL)).bind (Feas.step [] ?_)
  let Δ := Γ.all fun i => Fin (s i * L i) → Bool
  have bits : Poly Δ fun i a l => i.2.1 (finProdFinEquiv (a,l)) := by
    apply Poly.lam (PolyEnum.fin hs.weaken)
    apply Poly.lam (PolyEnum.fin hL.weaken.weaken)
    let Ω := (Δ.all fun i => Fin (s i.1)).all fun q => Fin (L q.1.1)
    have a : Poly Ω fun q => q.1.2.1 := Poly.var.weaken
    have l : Poly Ω fun q => q.2.1 := Poly.var
    exact Poly.var.weaken.weaken.app (hL.toPoly.weaken.weaken.weaken.fin_prodEquiv (a.mk l))
  exact tableauCoinOutput_uniform_poly (Γ := Δ) (fun i => hz i.1) (fun i => pres i.1)
    (fun i => size i.1) (fun i => hg i.1) hp.weaken hn.weaken hδ.weaken hg'.weaken
    hj.weaken ht.weaken hc.weaken hs.weaken roomBound.weaken hb.weaken hCells.weaken hx.weaken hB.weaken bits

end PrimeFiltration.OneField
