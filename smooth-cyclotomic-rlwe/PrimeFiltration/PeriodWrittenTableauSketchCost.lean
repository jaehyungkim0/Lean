import PrimeFiltration.PeriodWrittenTableauSketch
import PrimeFiltration.PeriodCalculusMetricCost

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square Matrix

section
variable {Γ : Ctx} {p n δ j : Γ.ι → ℕ} {g : ℕ}
    {b : Γ.ι → ℚ} {cells : Γ.ι → List (List ℕ)}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {B : ∀ i, Matrix (Fin (Enumeration.card (SST ((2*j i) • ω (δ i) g))))
      (Fin (Enumeration.card (SST ((2*j i) • ω (δ i) g)))) (Fin (n i) → ℚ)}

private abbrev tableauBatch (n δ j g : ℕ) :=
  sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)

set_option maxHeartbeats 1200000 in
/-- Polynomial cost of forming the batch from written data with fixed
minor size and a polynomial bound on the batch count and tableau room. -/
theorem writtenTableauSketch_poly
    {bits : ∀ i, Fin (tableauBatch (n i) (δ i) (j i) g) →
      Fin (inputFactors (p i) (cells i) (B i)).length → Bool}
    (hg : ∀ i, g ≤ δ i) (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hj : PolyU Γ j) (ht : PolyU Γ fun i => tg (δ i) g) (hc : Poly Γ fun i => cLow (δ i))
    (hs : PolyU Γ fun i => tableauBatch (n i) (δ i) (j i) g)
    (roomBound : PBd Γ fun i => room (δ i) (2*j i))
    (hb : Poly Γ b) (hCells : Poly Γ cells) (hx : Poly Γ x) (hB : Poly Γ B)
    (hbits : Poly Γ bits) :
    Poly Γ fun i => (writtenTableauSketch (p i) (b i) (cells i) (x i) (hg i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) g))) (B i)).2 (bits i) := by
  have hm := (Poly.un_const 2).un_mul hj
  have frame := Flags.power hδ (Poly.const g) hm.toPoly roomBound fun _ => le_rfl
  have tables := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have metric := writtenRectangularMetric_poly hg (PolyEnum.fin hn) hδ hm roomBound tables hx.snd
  exact computedSketchTrial_poly hp hn frame.enum.enumCard ht hc hs hb hCells hB metric hbits

set_option maxHeartbeats 1200000 in
/-- Polynomial cost of the exact test on an arbitrary written batch,
under the same fixed-minor and room bounds as the written trial. -/
theorem writtenTableauAccept_poly
    {rows : ∀ i, Fin (tableauBatch (n i) (δ i) (j i) g) →
      Fin (Enumeration.card (SST ((2*j i) • ω (δ i) g))) → Fin (n i) → ℚ}
    (hg : ∀ i, g ∈ Set.Ioo 0 (δ i)) (hp : Poly Γ p) (hn : PolyU Γ n)
    (hδ : PolyU Γ δ) (hj : PolyU Γ j) (hs : PolyU Γ fun i => tableauBatch (n i) (δ i) (j i) g)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hb : Poly Γ b) (hCells : Poly Γ cells) (hx : Poly Γ x) (hB : Poly Γ B) (hRows : Poly Γ rows) :
    Poly Γ fun i => writtenTableauAccept (p i) (b i) (cells i) (x i) (hg i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) g)))
      (Enumeration.equiv (SST (j i • ω (δ i) g))) (B i) (rows i) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have highRoom : PBd Γ fun i => room (δ i) (2*j i) :=
    roomBound.of_le fun i => room_mono (δ i) (by omega)
  have lowRoom : PBd Γ fun i => room (δ i) (j i) :=
    roomBound.of_le fun i => room_mono (δ i) (by omega)
  have upper := Flags.power hδ (Poly.const g) hm.toPoly highRoom fun _ => le_rfl
  have lower := Flags.power hδ (Poly.const g) hj.toPoly lowRoom fun _ => le_rfl
  let en := PolyEnum.fin hn
  have tables := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have highMetric := writtenRectangularMetric_poly (fun i => (hg i).2.le) en hδ hm highRoom tables hx.snd
  have lowMetric := writtenRectangularMetric_poly (fun i => (hg i).2.le) en hδ hj lowRoom tables hx.snd
  have project := periodCalculusProject_poly hg en hδ (Poly.const g) hj roomBound
  have lift := periodCalculusLift_poly hg en hδ (Poly.const g) hj highRoom
  exact computedSketchAccept_poly hp hn (PolyEnum.fin upper.enum.enumCard) (PolyEnum.fin lower.enum.enumCard)
    hs hb hCells project lift hB highMetric lowMetric hRows

end
end PrimeFiltration.OneField
