import PrimeFiltration.PeriodQuadricPreparation
import PrimeFiltration.PeriodQuadricLowDataCost
import PrimeFiltration.PeriodTableauLowRankCost

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module NumberField
open scoped MatrixOrder

variable {Γ : Ctx} {p n δ g j Θ D : Γ.ι → ℕ} {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}
  {K₀ : Γ.ι → Type} [∀ i, Field (K₀ i)] [∀ i, NumberField (K₀ i)]
  [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K₀ i)]
  {ζ : ∀ i, K₀ i} {E : ∀ i, IntermediateField ℚ (K₀ i)} [∀ i, IsTotallyReal (E i)]
  {θ : ∀ i, Basis (Fin (n i)) ℚ (E i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}

private abbrev α (i : Γ.ι) := AlphaEven (hg i) (2*j i)
private noncomputable abbrev r (i : Γ.ι) := Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))
private noncomputable abbrev s (i : Γ.ι) (a : α (hg := hg) (j := j) i) := Enumeration.card (SST a.1.nu)
private noncomputable abbrev upper (i : Γ.ι) := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
private noncomputable abbrev lower (i : Γ.ι) := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
private noncomputable abbrev cov (i : Γ.ι) :=
  WrittenCovariance (n := n i) (r := r (δ := δ) (g := g) (j := j) i)

set_option maxHeartbeats 2200000 in
/-- Polynomial feasibility of the actual bounded written quadric,
including the transition between all three accepted stages. -/
theorem writtenQuadric_feas (cs : ℕ)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (pres : ∀ i, IsPeriodPresentation (ζ i) (E i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (E i) (K₀ i))
    (realField : ∀ i (w : E i →+* ℂ), ∃ v : E i →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : ∀ i, LatData (E i) (Fin (δ i))) (v₀ : ∀ i, Place (E i)) (hjMin : ∀ i, 2 ≤ j i)
    {x : ∀ i, WrittenLattice (n i) (δ i)} (hxU : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    {a₀ G : ∀ i, cov (n := n) (δ := δ) (g := g) (j := j) i}
    {pieces : ∀ i, WrittenTableauMajorants (n i) (s (hg := hg) (j := j) i)}
    (m₀ : ∀ i, MForm (E i) (SST ((2*j i) • ω (δ i) (g i))))
    (major : ∀ i (a : α (hg := hg) (j := j) i), MForm (E i) (SST a.1.nu))
    (hΘPos : ∀ i, 0 < Θ i)
    (good₀ : ∀ i, (calculus (U i) (hg i) (j i)).L.IsMajorized (m₀ i))
    (good : ∀ i a, a ≠ ⊥ → ((calculus (U i) (hg i) (j i)).fil.L a).IsMajorized (major i a))
    (h₀ : ∀ i, (a₀ i).map (θ i).equivFun.symm = (m₀ i).φ.submatrix (upper i) (upper i))
    (hG : ∀ i, (G i).map (θ i).equivFun.symm = (m₀ i).G.submatrix (upper i) (upper i))
    (hp₀ : ∀ i a, a ≠ ⊥ → (pieces i a).1.map (θ i).equivFun.symm =
      (major i a).φ.submatrix (Enumeration.equiv (SST a.1.nu)) (Enumeration.equiv (SST a.1.nu)))
    (hpG : ∀ i a, a ≠ ⊥ → (pieces i a).2.map (θ i).equivFun.symm =
      (major i a).G.submatrix (Enumeration.equiv (SST a.1.nu)) (Enumeration.equiv (SST a.1.nu)))
    (topDim : ∀ i, r (δ := δ) (g := g) (j := j) i * n i ≤ D i)
    (subDim : ∀ i a, a ≠ ⊥ → s (hg := hg) (j := j) i a * n i ≤ D i)
    (weighted : ∀ i, let C := calculus (U i) (hg i) (j i)
      ∑ a with a ≠ ⊥, (C.w a : ℝ) * Real.sqrt (major i a).s ≤ periodQuadricMass (Θ i) (m₀ i).s)
    (refBudget : ∀ i, let C := calculus (U i) (hg i) (j i)
      4 * latticeRoundingTheta (p i) (finrank ℚ (E i)) C.nZ * (2 : ℝ)^C.t ≤ Θ i)
    (shapeBudget : ∀ i, let C := calculus (U i) (hg i) (j i)
      32 * periodQuadricErrorFactor (p i) (finrank ℚ (E i)) C.nZ ≤ Θ i)
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (hΘ : Poly Γ Θ) (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hBatch : PolyU Γ fun i => sketchBatchSize (n i) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i)))
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x)
    (ha₀ : Poly Γ a₀) (hG' : Poly Γ G) (hPieces : Poly Γ pieces)
    (hM : Poly Γ fun i => (m₀ i).s) (hScales : Poly Γ fun i a => (major i a).s) :
    Feas Γ (fun _ => baseAns cs) fun i => writtenQuadric (p i) (Θ i) (writeCells (A i)) (x i)
      (upper (δ := δ) (g := g) (j := j) i) (lower (δ := δ) (g := g) (j := j) i)
      (fun a => Enumeration.equiv (SST a.1.nu)) (a₀ i) (G i) (m₀ i).s (pieces i) (fun a => (major i a).s) := by
  let I₀ i := periodQuadricCenterScale (Θ i) (m₀ i).s
  let lam i := periodQuadricLevel (Θ i) (m₀ i).s
  let e := upper (δ := δ) (g := g) (j := j)
  let f := lower (δ := δ) (g := g) (j := j)
  let width := r (δ := δ) (g := g) (j := j)
  let fibre := s (hg := hg) (j := j)
  let Ta := α (hg := hg) (j := j)
  let V i := Fin (width i) → Fin (n i) → ℚ
  let W i := WrittenTableauFunctionals (n i) (fibre i)
  let part (i : Γ.ι) (a : Ta i) := Enumeration.equiv (SST a.1.nu)
  let ρ i := writtenQuadricTolerances (p i) (n i) (hg i) (j i) (fun a => (major i a).s)
  let first i := Alg.tries 3 (writtenQuadricFlagFunctional (p i) (writeCells (A i)) (x i)
    (e i) (f i) (I₀ i) (a₀ i) (G i))
  let low i χ := writtenQuadricLow (p i) (Θ i) (writeCells (A i)) (x i)
    (e i) (f i) (part i) (m₀ i).s (pieces i) (fun a => (major i a).s) χ
  let Δ := Γ.ext V fun i χ => (first i).Out (baseAns cs) (some χ)
  let Ω := Δ.ext (fun q => W q.1) fun q η => (low q.1 q.2.1).Out (baseAns cs) (some η)
  have mainRoom : PBd Γ fun i => room (δ i) (2*j i) := roomBound.of_le fun i => room_mono (δ i) (by omega)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ width := (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base.enum.enumCard
  let lowerFrame := Flags.power hδ hg' hj.toPoly mainRoom fun _ => by omega
  have hSc := periodQuadricScales_poly hΘ hM
  have hI : Poly Γ I₀ := hSc.snd.snd
  have hLam : Poly Γ lam := hSc.snd.fst
  have hT := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have hB := writtenWeylMetric_poly hn hδ lowerFrame hT hx.snd
  have hρ : Poly Γ ρ := writtenQuadricTolerances_poly hg hp hn.toPoly hδ hg' hj roomBound hScales
  have hFirst : Feas Γ (fun _ => baseAns cs) first := Feas.tries (Poly.un_const 3)
    (writtenQuadricFlagFunctional_feas cs hg hp hn hδ hg' hj mainRoom hCells hx hI ha₀ hG')
  let forms (q : Δ.ι) := writtenQuadricFormData (p q.1) (Θ q.1) (writeCells (A q.1)) (x q.1)
    (e q.1) (f q.1) (m₀ q.1).s q.2.1
  have hForms : Poly Δ forms := writtenQuadricForms_poly (Γ := Δ) (fun q => hg q.1) hn.weaken hδ.weaken
    hg'.weaken hj.weaken mainRoom.weaken hT.weaken hB.weaken hI.weaken Poly.var
  have pre := periodRationalFormScale_poly hn.weaken hr.weaken
    (periodWrittenFormSub_poly hn.weaken hr.weaken hForms.fst hForms.snd) hLam.weaken
  have hLow : Feas Δ (fun _ => baseAns cs) fun q => low q.1 q.2.1 :=
    writtenTableauRoundingLoop_feas (Γ := Δ) (hg := fun q => hg q.1) (fun q => K₀ q.1) cs
      (fun q => hz q.1) (fun q => pres q.1) (fun q => size q.1) (fun q => U q.1) (fun q => hjMin q.1)
      hp.weaken hn.weaken hδ.weaken hg'.weaken hj.weaken roomBound.weaken hCells.weaken hx.weaken
      (writtenQuadricLowSet_poly hg hδ hg' hj roomBound).weaken pre hPieces.weaken hρ.weaken
  let d (q : Ω.ι) := writtenQuadricPreparedData (p q.1.1) (Θ q.1.1) (writeCells (A q.1.1)) (x q.1.1)
    (e q.1.1) (f q.1.1) (part q.1.1) (m₀ q.1.1).s q.1.2.1 q.2.1
  have hd : Poly Ω d :=
    writtenQuadricLowData_poly (Γ := Ω) (hg := fun q => hg q.1.1) hn.weaken.weaken hδ.weaken.weaken
      hg'.weaken.weaken hj.weaken.weaken roomBound.weaken.weaken hLam.weaken.weaken
      hForms.fst.weaken hForms.snd.weaken Poly.var
  have bounds (q : Ω.ι) := writtenQuadricPreparedData_between (hz q.1.1) (pres q.1.1) (size q.1.1)
    (realField q.1.1) (x q.1.1) (U q.1.1) (hxU q.1.1) (v₀ q.1.1) (hjMin q.1.1)
    (e q.1.1) (f q.1.1) (part q.1.1) (a₀ q.1.1) (G q.1.1) (m₀ q.1.1) (pieces q.1.1) (major q.1.1)
    (hΘPos q.1.1) (good₀ q.1.1) (good q.1.1) (h₀ q.1.1) (hG q.1.1) (hp₀ q.1.1) (hpG q.1.1)
    (topDim q.1.1) (subDim q.1.1) (weighted q.1.1) (refBudget q.1.1) (shapeBudget q.1.1)
    (baseAns cs) q.1.2.1 q.2.1 q.1.2.2 q.2.2
  have positive (q : Ω.ι) : 0 < lam q.1.1 :=
    (periodQuadricScales_spec (hΘPos q.1.1) (good₀ q.1.1).s_pos).2.1
  let high (q : Ω.ι) := writtenTableauLowRank (p q.1.1) (writeCells (A q.1.1)) (x q.1.1)
    (e q.1.1) (f q.1.1) (part q.1.1) (lam q.1.1) (d q).1 (d q).2.1 (d q).2.2 (pieces q.1.1) (ρ q.1.1)
  have hHigh : Feas Ω (fun _ => baseAns cs) high :=
    writtenTableauLowRank_feas (Γ := Ω) (hg := fun q => hg q.1.1) cs (fun q => hz q.1.1) (fun q => pres q.1.1)
      (fun q => size q.1.1) (fun q => realField q.1.1) (fun q => U q.1.1) (fun q => v₀ q.1.1) (fun q => hjMin q.1.1)
      (fun q => hxU q.1.1) positive (fun q v => (bounds q v).1) (fun q v => (bounds q v).2)
      hp.weaken.weaken hn.weaken.weaken hδ.weaken.weaken hg'.weaken.weaken hj.weaken.weaken roomBound.weaken.weaken
      hBatch.weaken.weaken hCells.weaken.weaken hx.weaken.weaken hLam.weaken.weaken hd.fst hd.snd.fst hd.snd.snd
      hPieces.weaken.weaken hρ.weaken.weaken
  let last (q : Ω.ι) := Alg.tries 3 (high q)
  have hLast : Feas Ω (fun _ => baseAns cs) last := Feas.tries (Poly.un_const 3) hHigh
  let M (q : Ω.ι) := cov (n := n) (δ := δ) (g := g) (j := j) q.1.1
  let Ξ := Ω.all fun q => Option (M q × M q)
  have attach : Poly Ξ fun q => q.2.1.map (fun b => (q.1.1.2.1, b)) := by
    apply Poly.option_map Poly.var
    exact Poly.var.weaken.weaken.weaken.mk Poly.var
  let Ξ' := Ω.ext (fun q => Option (M q × M q)) fun q => (last q).Out (baseAns cs)
  have finishPoly : Poly Ξ' fun q => q.2.1.map (fun b => (q.1.1.2.1, b)) :=
    attach.extMono (fun _ _ _ => trivial)
  have finishing := hLast.bind (k := fun q o => Alg.step [] (o.map fun b => (q.1.2.1,b)))
    (Feas.step [] finishPoly)
  let finish (i : Γ.ι) (χ : V i) (η : W i) :=
    let data := writtenQuadricPreparedData (p i) (Θ i) (writeCells (A i)) (x i)
      (e i) (f i) (part i) (m₀ i).s χ η
    let stage := writtenTableauLowRank (p i) (writeCells (A i)) (x i) (e i) (f i) (part i)
      (lam i) data.1 data.2.1 data.2.2 (pieces i) (ρ i)
    (Alg.tries 3 stage).bind fun o => Alg.step [] (o.map fun b => (χ,b))
  change Feas Γ (fun _ => baseAns cs) fun i => (first i).andThen fun χ =>
    (low i χ).andThen (finish i χ)
  exact hFirst.andThen (hLow.andThen finishing)

end PrimeFiltration.OneField
