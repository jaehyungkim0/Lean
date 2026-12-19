import PrimeFiltration.PeriodTableauGrid
import PrimeFiltration.PeriodTableauUniformLoopCost

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField
open scoped MatrixOrder

private abbrev UpperTableaux (δ g j : ℕ) := SST ((2*j) • ω δ g)
private abbrev LowerTableaux (δ g j : ℕ) := SST (j • ω δ g)
private abbrev batchCount (n δ j g : ℕ) := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)

set_option maxHeartbeats 1400000 in
theorem writtenTableauGrid_uniform_poly {Γ : Ctx} {p n δ j g : Γ.ι → ℕ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {E : ∀ i, IntermediateField ℚ (K i)}
    {θ : ∀ i, Basis (Fin (n i)) ℚ (E i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    {b : Γ.ι → ℚ} {x : ∀ i, WrittenLattice (n i) (δ i)}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (E i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (E i) (K i))
    (hg : ∀ i, g i ≤ δ i) (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g)
    (hj : PolyU Γ j) (ht : PolyU Γ fun i => tg (δ i) (g i)) (hc : Poly Γ fun i => cLow (δ i))
    (hs : Poly Γ fun i => batchCount (n i) (δ i) (j i) (g i))
    (roomBound : PBd Γ fun i => room (δ i) (2*j i))
    (hb : Poly Γ b) (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) :
    Poly Γ fun i => writtenTableauGrid (p i) (b i) (writeCells (A i)) (x i) (hg i)
      (Enumeration.equiv (UpperTableaux (δ i) (g i) (j i))) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have frame := Flags.power hδ hg' hm.toPoly roomBound fun _ => le_rfl
  have metric := writtenRectangularMetric_input_poly hz pres size hg hp hn hδ hg' hm roomBound hCells hx
  exact sketchGrid_poly hp hn frame.enum.enumCard ht hc hs hb hCells metric

set_option maxHeartbeats 2000000 in
/-- Whole-loop feasibility with variable minor size and supplied polynomial
tableau, batch, and round-count bounds. The domains of the mutable states
are bounded using the immutable sketch grid. -/
theorem tableauHistoryLoop_uniform_feas
    {Γ : Ctx} {p n δ j R g : Γ.ι → ℕ} {b : Γ.ι → ℚ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {x : ∀ i, WrittenLattice (n i) (δ i)} {U : ∀ i, LatData (F i) (Fin (δ i))}
    {K₁ : ∀ i, WrittenCovariance (n := n i) (r := Enumeration.card (UpperTableaux (δ i) (g i) (j i)))}
    (cs : ℕ)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i l, (A i l).card = finrank (F i) (K i))
    (realField : ∀ i (w : F i →+* ℂ), ∃ v : F i →+* ℝ, w = Complex.ofRealHom.comp v)
    (hxU : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    (v₀ : ∀ i, Place (F i)) (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (hjMin : ∀ i, 2 ≤ j i) (hbPos : ∀ i, 0 < b i)
    (lo : ∀ i (v : Place (F i)), ((b i : ℝ)/12) • (calculus (U i) (hg i) (j i)).L.T.map v ≤
      (decodeTableauForm (θ i) (Enumeration.equiv (UpperTableaux (δ i) (g i) (j i))) (K₁ i)).map v)
    (hi : ∀ i (v : Place (F i)),
      (decodeTableauForm (θ i) (Enumeration.equiv (UpperTableaux (δ i) (g i) (j i))) (K₁ i)).map v ≤
      (2*(b i : ℝ)/3) • (calculus (U i) (hg i) (j i)).L.T.map v)
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g)
    (hj : PolyU Γ j) (ht : PolyU Γ fun i => tg (δ i) (g i)) (hc : Poly Γ fun i => cLow (δ i))
    (hs : PolyU Γ fun i => batchCount (n i) (δ i) (j i) (g i))
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hb : Poly Γ b) (hCells : Poly Γ fun i => writeCells (A i))
    (hx : Poly Γ x) (hK : Poly Γ K₁) (hR : PolyU Γ R) :
    Feas Γ (fun _ => baseAns cs) fun i => tableauHistoryLoop (p i) (b i) (writeCells (A i)) (x i) (hg i)
      (Enumeration.equiv (UpperTableaux (δ i) (g i) (j i))) (Enumeration.equiv (LowerTableaux (δ i) (g i) (j i)))
      (K₁ i) (R i) := by
  classical
  let e i := Enumeration.equiv (UpperTableaux (δ i) (g i) (j i))
  let f i := Enumeration.equiv (LowerTableaux (δ i) (g i) (j i))
  let C i := calculus (U i) (hg i) (j i)
  let valid i := valid_calculus (U i) (hg i) (j i) (hjMin i)
  let r i := Enumeration.card (UpperTableaux (δ i) (g i) (j i))
  let s i := batchCount (n i) (δ i) (j i) (g i)
  let K₀ i := decodeTableauForm (θ i) (e i) (K₁ i)
  let T i := periodMultiplicationTable (p i) (readPeriodCells (n i) (writeCells (A i)))
  let grid i := writtenTableauGrid (p i) (b i) (writeCells (A i)) (x i) (hg i).2.le (e i)
  let decode i (hist : WrittenCovarianceHistory (n i) (r i)) l :=
    decodeTableauForm (θ i) (e i) (hist.getD l 0)
  let Good i (hist : WrittenCovarianceHistory (n i) (r i)) :=
    TableauSumInv (C i) (s i) (b i) (K₀ i) (decode i hist) hist.length ∧
      ∀ D ∈ hist, TableauGridCovariance (T i) (grid i) (s i) D
  have highRoom : PBd Γ fun i => room (δ i) (2*j i) :=
    roomBound.of_le fun i => room_mono (δ i) (by omega)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have frame := Flags.power hδ hg' hm.toPoly highRoom fun _ => le_rfl
  have hr : PolyU Γ r := frame.enum.enumCard
  have hT : Poly Γ T := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have hGrid : Poly Γ grid :=
    writtenTableauGrid_uniform_poly hz pres size (fun i => (hg i).2.le) hp hn hδ hg' hj ht hc hs.toPoly highRoom hb hCells hx
  have smallHist : Small Γ (fun i => WrittenCovarianceHistory (n i) (r i))
      (fun i hist => Good i hist ∧ hist.length ≤ R i) :=
    ((tableauGridCovariance_small hn hr hs hT hGrid).list hR.bd).mono
      (fun _ _ h => ⟨h.2, h.1.2⟩)
  refine tableauHistoryLoop_uniform_feas_of_small cs hz pres size hg hp hn hδ hg' hj ht hc hs roomBound hb hCells hx hK hR
    Good (fun i => ⟨tableauSum_zero (C i) (K₀ i) _ (s i) (hbPos i).le, by simp⟩) ?_ smallHist
  intro i hist good _
  dsimp only
  let P := rationalTableauProject (hg i) (e i)
  let B := nextTableauCovariance P (K₁ i) hist
  let X := tableauToSketch (C i) (K₀ i) (decode i hist) hist.length
  have project : (C i).projMat.submatrix (Prod.map (e i) (e i)) (Prod.map (e i) (e i)) =
    (P.map (Rat.cast : ℚ → F i))ᵀ := rfl
  have matrix : B.map (θ i).equivFun.symm = X.submatrix (e i) (e i) :=
    nextTableauCovariance_eq (C i) (θ i) (e i) (valid i) P project (K₁ i) hist
  have eligible v := good.1.toSketch_between (C i) (hbPos i).le (lo i) (hi i) v
  have sound := tableauCoinTrial_sure (hz i) (pres i) (size i) (realField i)
    (x i) (U i) (hxU i) (v₀ i) (hg i) (hjMin i) (e i) (f i) (b i) (hbPos i)
    B X matrix (baseAns cs)
  have gridBound := tableauCoinTrial_grid (hz i) (pres i) (size i) (realField i)
    (x i) (U i) (hxU i) (v₀ i) (hg i) (e i) (f i) (b i) (hbPos i) B X matrix
    (fun v => (eligible v).1) (fun v => (eligible v).2) (baseAns cs)
  intro opt out D accepted
  obtain ⟨z,cov,sketch⟩ := sound opt out D accepted
  refine ⟨tableauHistory_append (C i) (θ i) (e i) (valid i) (hbPos i).le (K₀ i) hist D good.1 cov sketch, ?_⟩
  intro E hE
  rcases List.mem_append.1 hE with inHist | last
  · exact good.2 E inHist
  · have eq : E = D := List.mem_singleton.1 last
    exact eq.symm ▸ gridBound opt out D accepted

end PrimeFiltration.OneField
