import PrimeFiltration.PeriodWrittenTableauSketch
import PrimeFiltration.PeriodRectangularUniform

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField

section
variable {Γ : Ctx} {p n δ j g : Γ.ι → ℕ}
    {b : Γ.ι → ℚ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {E : ∀ i, IntermediateField ℚ (K i)}
    {θ : ∀ i, Basis (Fin (n i)) ℚ (E i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {B : ∀ i, Matrix (Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))))
      (Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i))))) (Fin (n i) → ℚ)}

set_option maxHeartbeats 1200000 in
/-- Cost of the exact existing rectangular metric for certified period input. -/
theorem writtenRectangularMetric_input_poly {m : Γ.ι → ℕ}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (E i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (E i) (K i))
    (hg : ∀ i, g i ≤ δ i) (hp : Poly Γ p) (hn : PolyU Γ n)
    (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hm : PolyU Γ m)
    (roomBound : PBd Γ fun i => room (δ i) (m i))
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) :
    Poly Γ fun i => writtenRectangularMetric
      (periodMultiplicationTable (p i) (readPeriodCells (n i) (writeCells (A i)))) (x i).2 (hg i)
      (Enumeration.equiv (SST (m i • ω (δ i) (g i)))) := by
  have tables := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  refine (writtenRectangularMetricUniform_poly hg hn hδ hg' hm roomBound tables hx.snd).congr ?_
  intro i
  rw [readPeriodCells_write]
  exact writtenRectangularMetricUniform_eq (hz i) (pres i) (size i) (x i).2 (hg i)
    (Enumeration.equiv (SST (m i • ω (δ i) (g i))))

private abbrev tableauBatch (n δ j g : ℕ) :=
  sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)

set_option maxHeartbeats 1200000 in
/-- Polynomial cost of forming the batch from written data with a variable
minor size and a polynomial bound on the batch count and tableau room. -/
theorem writtenTableauSketch_uniform_poly
    {bits : ∀ i, Fin (tableauBatch (n i) (δ i) (j i) (g i)) →
      Fin (inputFactors (p i) (writeCells (A i)) (B i)).length → Bool}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (E i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (E i) (K i))
    (hg : ∀ i, g i ≤ δ i) (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g)
    (hj : PolyU Γ j) (ht : PolyU Γ fun i => tg (δ i) (g i)) (hc : Poly Γ fun i => cLow (δ i))
    (hs : PolyU Γ fun i => tableauBatch (n i) (δ i) (j i) (g i))
    (roomBound : PBd Γ fun i => room (δ i) (2*j i))
    (hb : Poly Γ b) (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hB : Poly Γ B)
    (hbits : Poly Γ bits) :
    Poly Γ fun i => (writtenTableauSketch (p i) (b i) (writeCells (A i)) (x i) (hg i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (B i)).2 (bits i) := by
  have hm := (Poly.un_const 2).un_mul hj
  have frame := Flags.power hδ hg' hm.toPoly roomBound fun _ => le_rfl
  have metric := writtenRectangularMetric_input_poly hz pres size hg hp hn hδ hg' hm roomBound hCells hx
  exact computedSketchTrial_poly hp hn frame.enum.enumCard ht hc hs hb hCells hB metric hbits

set_option maxHeartbeats 1200000 in
/-- Polynomial cost of the exact test on an arbitrary written batch,
with variable minor size under the tableau-room bound. -/
theorem writtenTableauAccept_uniform_poly
    {rows : ∀ i, Fin (tableauBatch (n i) (δ i) (j i) (g i)) →
      Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))) → Fin (n i) → ℚ}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (E i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (E i) (K i))
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (hp : Poly Γ p) (hn : PolyU Γ n)
    (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j) (hs : PolyU Γ fun i => tableauBatch (n i) (δ i) (j i) (g i))
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hb : Poly Γ b) (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hB : Poly Γ B) (hRows : Poly Γ rows) :
    Poly Γ fun i => writtenTableauAccept (p i) (b i) (writeCells (A i)) (x i) (hg i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i)))) (B i) (rows i) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have highRoom : PBd Γ fun i => room (δ i) (2*j i) :=
    roomBound.of_le fun i => room_mono (δ i) (by omega)
  have lowRoom : PBd Γ fun i => room (δ i) (j i) :=
    roomBound.of_le fun i => room_mono (δ i) (by omega)
  have upper := Flags.power hδ hg' hm.toPoly highRoom fun _ => le_rfl
  have lower := Flags.power hδ hg' hj.toPoly lowRoom fun _ => le_rfl
  let en := PolyEnum.fin hn
  have highMetric := writtenRectangularMetric_input_poly hz pres size (fun i => (hg i).2.le)
    hp hn hδ hg' hm highRoom hCells hx
  have lowMetric := writtenRectangularMetric_input_poly hz pres size (fun i => (hg i).2.le)
    hp hn hδ hg' hj lowRoom hCells hx
  have project := periodCalculusProject_poly hg en hδ hg' hj roomBound
  have lift := periodCalculusLift_poly hg en hδ hg' hj highRoom
  exact computedSketchAccept_poly hp hn (PolyEnum.fin upper.enum.enumCard) (PolyEnum.fin lower.enum.enumCard)
    hs hb hCells project lift hB highMetric lowMetric hRows


end
end PrimeFiltration.OneField
