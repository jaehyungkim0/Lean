import PrimeFiltration.PeriodImprovementTrial

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix

/-- Written plane replies are capped by a polynomial of the query size in
the feasibility model. -/
def writtenPlaneAnswers (n power : ℕ) : AllowedAnswers (writtenPlaneSig n) :=
  fun q => {a | leafCount a ≤ (1+leafCount q)^power}

theorem writtenImprovementReply_poly {Γ : Ctx} {p Θ n r : Γ.ι → ℕ}
    {cells : Γ.ι → List (List ℕ)} {a₀ s : Γ.ι → ℚ}
    {q G : ∀ i, WrittenCovariance (n := n i) (r := r i)}
    {χ : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    {X : ∀ i, Submodule ℤ (Fin (r i) → Fin (n i) → ℚ)}
    {S : ∀ i, WrittenImprovementSample (n i) (r i)} {reply : ∀ i, WrittenPlaneReply (n i)}
    (hp : Poly Γ p) (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hr : PolyU Γ r)
    (hCells : Poly Γ cells) (ha₀ : Poly Γ a₀) (hs : Poly Γ s) (hq : Poly Γ q) (hG : Poly Γ G)
    (hχ : Poly Γ χ) (hX : Poly Γ X) (fg : ∀ i, (X i).FG) (hS : Poly Γ S) (hReply : Poly Γ reply) :
    Poly Γ fun i => writtenImprovementReply (p i) (Θ i) (cells i) (a₀ i) (s i) (q i) (G i)
      (χ i) (X i) (S i) (reply i) := by
  classical
  let T i := periodMultiplicationTable (p i) (readPeriodCells (n i) (cells i))
  let w i := writtenImprovementPlaneQuery (Θ i) (S i).2.2
  let form i (H : Matrix (Fin 2) (Fin 2) (Fin (n i) → ℚ)) : Option (WrittenImprovementTrialResult (n i) (r i)) :=
    if writtenPlaneFormAccept (T i) (a₀ i) (w i) H then
      some (.inl (writtenImprovementMajorant (T i) (Θ i) (a₀ i) (s i) (q i) (G i) (χ i) (S i) H)) else none
  let line i (z : Fin (n i) → ℚ) : Option (WrittenImprovementTrialResult (n i) (r i)) :=
    if writtenPlaneLineAccept (T i) (w i) z then
      some (.inr (writtenImprovementCut (T i) (X i) (S i).1 (χ i) z)) else none
  have table : Poly Γ T := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have query : Poly Γ w := writtenImprovementPlaneQuery_poly hΘ hS.snd.snd
  have res : Poly Γ fun i => (reply i).casesOn (motive := fun _ => Option (WrittenImprovementTrialResult (n i) (r i))) (form i) (line i) := by
    apply Poly.sumCases hReply
    · apply Poly.ite'
      · exact writtenPlaneFormAccept_poly hn.weaken table.weaken ha₀.weaken query.weaken Poly.var
      · exact (writtenImprovementMajorant_poly hΘ.weaken hn.weaken hr.weaken table.weaken ha₀.weaken
          hs.weaken hq.weaken hG.weaken hχ.weaken hS.weaken Poly.var).inl.some
      · exact Poly.none
    · apply Poly.ite'
      · exact writtenPlaneLineAccept_poly hn.weaken table.weaken query.weaken Poly.var
      · exact (writtenImprovementCut_poly hn.weaken hr.weaken table.weaken hX.weaken
          (fun i => fg i.1) hS.fst.weaken hχ.weaken Poly.var).inr.some
      · exact Poly.none
  exact res.congr fun i => by cases reply i <;> rfl

private theorem writtenPlaneAsk_feas {Γ : Ctx} {n : Γ.ι → ℕ} (cs power : ℕ)
    {w : ∀ i, WrittenShearQuery (n i)} (hw : Poly Γ w) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
      Alg.ask (S := WrittenImprovementSig (n i)) (Sum.inr (w i)) := by
  apply Feas.ask ((PolyT.const _).cons hw)
  exact Small.of_le (((PBd.const 1).add hw.leafCount).pow power) fun i a h => h

variable {Γ : Ctx} {p Θ n δ g j : Γ.ι → ℕ}

private noncomputable abbrev upperWidth (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

set_option maxHeartbeats 2100000 in
theorem writtenImprovementTrial_feas (cs power : ℕ)
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) {cells : Γ.ι → List (List ℕ)}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {a₀ s : Γ.ι → ℚ}
    {q G : ∀ i, WrittenCovariance (n := n i) (r := upperWidth (δ := δ) (g := g) (j := j) i)}
    {χ : ∀ i, Fin (upperWidth (δ := δ) (g := g) (j := j) i) → Fin (n i) → ℚ}
    {X : ∀ i, Submodule ℤ (Fin (upperWidth (δ := δ) (g := g) (j := j) i) → Fin (n i) → ℚ)}
    (hp : Poly Γ p) (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hg' : Poly Γ g) (hj : PolyU Γ j) (roomBound : PBd Γ fun i => room (δ i) (2*j i))
    (hCells : Poly Γ cells) (hx : Poly Γ x) (ha₀ : Poly Γ a₀) (hs : Poly Γ s)
    (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) (hX : Poly Γ X) (fg : ∀ i, (X i).FG) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
      writtenImprovementTrial (p i) (Θ i) (cells i) (x i)
        (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
        (Enumeration.equiv (SST (j i • ω (δ i) (g i))))
        (a₀ i) (s i) (q i) (G i) (χ i) (X i) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr := (Flags.power hδ hg' hm.toPoly roomBound fun _ => le_rfl).enum.enumCard
  have draw := writtenImprovementDraw_feas cs hg hp hΘ hn hδ hg' hj roomBound hCells hx hs hq hG hχ
  unfold writtenImprovementTrial
  refine (Feas.inl draw).andThen ?_
  apply Feas.bind (Feas.step [] (writtenImprovementPlaneQuery_poly hΘ.weaken Poly.var.snd.snd))
  apply Feas.bind (writtenPlaneAsk_feas cs power Poly.var)
  apply Feas.step []
  exact writtenImprovementReply_poly hp.weaken.weaken.weaken hΘ.weaken.weaken.weaken
    hn.weaken.weaken.weaken hr.weaken.weaken.weaken hCells.weaken.weaken.weaken
    ha₀.weaken.weaken.weaken hs.weaken.weaken.weaken hq.weaken.weaken.weaken hG.weaken.weaken.weaken
    hχ.weaken.weaken.weaken hX.weaken.weaken.weaken (fun i => fg i.1.1.1) Poly.var.weaken.weaken Poly.var

end PrimeFiltration.OneField
