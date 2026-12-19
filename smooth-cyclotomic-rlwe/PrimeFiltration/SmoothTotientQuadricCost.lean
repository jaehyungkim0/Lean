import PrimeFiltration.SmoothTotientQuadricPreparation
import PrimeFiltration.SmoothTotientTableauLowRankCost
import PrimeFiltration.PeriodQuadricProgramCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module NumberField OneField
open scoped MatrixOrder

section
variable {Γ : Ctx} {p n δ g j : Γ.ι → ℕ}
private noncomputable abbrev upperWidth (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

set_option maxHeartbeats 1300000 in
theorem smoothQuadricFlagFunctional_feas (cs : ℕ)
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {I : Γ.ι → ℚ}
    {a₀ G : ∀ i, Matrix (Fin (upperWidth (δ := δ) (g := g) (j := j) i))
      (Fin (upperWidth (δ := δ) (g := g) (j := j) i)) (Fin (n i) → ℚ)}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*j i))
    (hT : Poly Γ table) (ho : Poly Γ one) (hx : Poly Γ x) (hI : Poly Γ I) (ha₀ : Poly Γ a₀) (hG : Poly Γ G) :
    Feas Γ (fun _ => baseAns cs) fun i => smoothQuadricFlagFunctional (p i) (table i) (one i) (x i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i)))) (I i) (a₀ i) (G i) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let upper := Flags.power hδ hg' hm.toPoly roomBound fun _ => le_rfl
  let lower := Flags.power hδ hg' hj.toPoly roomBound fun _ => by omega
  have hr := upper.enum.enumCard
  have hu := lower.enum.enumCard
  have D := primePowerSharpRows_poly hn hT
  have W := tableWrittenWeylLattice_poly hn hδ upper hT ho hx
  have E := writtenSharpLatticeBasis_poly hn hr (writtenSharpLatticeRows_poly hn hr hT D W)
  have H := tableWrittenWeylMetric_poly hn hδ lower hT ho hx.snd
  have inc := writtenTableauInclusion_poly hδ hg' hj roomBound
  have ψ := writtenTableauPsiZero_poly hn hr hu inc H
  have c := periodRationalVectorScale_poly hn hr ψ hI
  have L := rationalTableauFlagLift_poly hg hδ hg' hj roomBound
  have cap := periodRationalFormScale_poly hn hu H (hI.rat_div (QL.Poly.const 4))
  exact smoothLatticeRoundingAlg_feas cs hn hr (hr.un_mul hn) hu hp hT E ha₀ hG c L cap

end

variable {Γ : Ctx} {p n δ g j Θ D : Γ.ι → ℕ} [∀ i, NeZero (p i)] {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}
  {K₀ : Γ.ι → Type} [∀ i, Field (K₀ i)] [∀ i, NumberField (K₀ i)]
  [∀ i, IsCyclotomicExtension {p i} ℚ (K₀ i)]
  {ζ : ∀ i, K₀ i} {E : ∀ i, IntermediateField ℚ (K₀ i)} [∀ i, IsTotallyReal (E i)]
  {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
  {θ : ∀ i, Basis (Fin (n i)) ℚ (E i)}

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
theorem smoothQuadric_feas (cs : ℕ)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    {basis : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (E i))}
    (hBasis : ∀ i j, (basis i j : E i) = θ i j)
    {cols₀ : ∀ i, Matrix (Fin ((hz i).powerBasis ℚ).dim) (Fin (n i)) ℚ}
    (cols : ∀ i j, (cols₀ i).col j = ((hz i).powerBasis ℚ).basis.equivFun ((basis i j : E i) : K₀ i))
    (short : ∀ i (v : Place (E i)) j, |v (basis i j : E i)| ≤ p i)
    (hTable : ∀ i, IsMultiplicationTable (θ i) (T i))
    {one : ∀ i, Fin (n i) → ℚ}
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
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
      4 * latticeRoundingTheta (n i*p i) (finrank ℚ (E i)) C.nZ * (2 : ℝ)^C.t ≤ Θ i)
    (shapeBudget : ∀ i, let C := calculus (U i) (hg i) (j i)
      32 * periodQuadricErrorFactor (n i*p i) (finrank ℚ (E i)) C.nZ ≤ Θ i)
    (hp : PolyU Γ p) (hN : PolyU Γ fun i => ((hz i).powerBasis ℚ).dim) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (hΘ : Poly Γ Θ) (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hBatch : PolyU Γ fun i => sketchBatchSize (n i) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i)))
    (hCols : Poly Γ cols₀) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (ha₀ : Poly Γ a₀) (hG' : Poly Γ G) (hPieces : Poly Γ pieces)
    (hM : Poly Γ fun i => (m₀ i).s) (hScales : Poly Γ fun i a => (major i a).s) :
    Feas Γ (fun _ => baseAns cs) fun i => smoothQuadric (p i) (Θ i) (cols₀ i) (T i) (one i) (x i)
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
  let ρ i := writtenQuadricTolerances (n i*p i) (n i) (hg i) (j i) (fun a => (major i a).s)
  let first i := Alg.tries 3 (smoothQuadricFlagFunctional (p i) (T i) (one i) (x i)
    (e i) (f i) (I₀ i) (a₀ i) (G i))
  let low i χ := smoothQuadricLow (p i) (Θ i) (T i) (one i) (x i)
    (e i) (f i) (part i) (m₀ i).s (pieces i) (fun a => (major i a).s) χ
  let Δ := Γ.ext V fun i χ => (first i).Out (baseAns cs) (some χ)
  let Ω := Δ.ext (fun q => W q.1) fun q η => (low q.1 q.2.1).Out (baseAns cs) (some η)
  have mainRoom : PBd Γ fun i => room (δ i) (2*j i) := roomBound.of_le fun i => room_mono (δ i) (by omega)
  have h2j : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ width := (Maps.Family.alpha (hg := hg) hδ hg' h2j roomBound).base.enum.enumCard
  let lowerFrame := Flags.power hδ hg' hj.toPoly mainRoom fun _ => by omega
  have hSc := periodQuadricScales_poly hΘ hM
  have hI : Poly Γ I₀ := hSc.snd.snd
  have hLam : Poly Γ lam := hSc.snd.fst
  have hB := tableWrittenWeylMetric_poly hn hδ lowerFrame hT ho hx.snd
  have wide := hn.toPoly.nat_mul hp.toPoly
  have hρ : Poly Γ ρ := writtenQuadricTolerances_poly hg wide hn.toPoly hδ hg' hj roomBound hScales
  have hFirst : Feas Γ (fun _ => baseAns cs) first := Feas.tries (Poly.un_const 3)
    (smoothQuadricFlagFunctional_feas cs hg hp.toPoly hn hδ hg' hj mainRoom hT ho hx hI ha₀ hG')
  let forms (q : Δ.ι) := smoothQuadricFormData (Θ q.1) (T q.1) (one q.1) (x q.1)
    (e q.1) (f q.1) (m₀ q.1).s q.2.1
  have hForms : Poly Δ forms := writtenQuadricForms_poly (Γ := Δ) (fun q => hg q.1) hn.weaken hδ.weaken
    hg'.weaken hj.weaken mainRoom.weaken hT.weaken hB.weaken hI.weaken Poly.var
  have pre := periodRationalFormScale_poly hn.weaken hr.weaken
    (periodWrittenFormSub_poly hn.weaken hr.weaken hForms.fst hForms.snd) hLam.weaken
  have hLow : Feas Δ (fun _ => baseAns cs) fun q => low q.1 q.2.1 :=
    smoothTableauRoundingLoop_feas (Γ := Δ) (hg := fun q => hg q.1) cs
      (fun q => hTable q.1) (fun q => hOne q.1) (fun q => U q.1) (fun q => hjMin q.1)
      hp.toPoly.weaken hn.weaken hδ.weaken hg'.weaken hj.weaken roomBound.weaken hT.weaken ho.weaken hx.weaken
      (writtenQuadricLowSet_poly hg hδ hg' hj roomBound).weaken pre hPieces.weaken hρ.weaken
  let d (q : Ω.ι) := smoothQuadricPreparedData (Θ q.1.1) (T q.1.1) (one q.1.1) (x q.1.1)
    (e q.1.1) (f q.1.1) (part q.1.1) (m₀ q.1.1).s q.1.2.1 q.2.1
  have hd : Poly Ω d :=
    writtenQuadricLowData_poly (Γ := Ω) (hg := fun q => hg q.1.1) hn.weaken.weaken hδ.weaken.weaken
      hg'.weaken.weaken hj.weaken.weaken roomBound.weaken.weaken hLam.weaken.weaken
      hForms.fst.weaken hForms.snd.weaken Poly.var
  have bounds (q : Ω.ι) := smoothQuadricPreparedData_between (hz q.1.1) (basis q.1.1) (hBasis q.1.1)
    (hTable q.1.1) (one q.1.1) (hOne q.1.1) (x q.1.1) (U q.1.1) (hxU q.1.1) (v₀ q.1.1) (hjMin q.1.1)
    (e q.1.1) (f q.1.1) (part q.1.1) (a₀ q.1.1) (G q.1.1) (m₀ q.1.1) (pieces q.1.1) (major q.1.1)
    (hΘPos q.1.1) (good₀ q.1.1) (good q.1.1) (h₀ q.1.1) (hG q.1.1) (hp₀ q.1.1) (hpG q.1.1)
    (topDim q.1.1) (subDim q.1.1) (weighted q.1.1) (refBudget q.1.1) (shapeBudget q.1.1)
    (baseAns cs) q.1.2.1 q.2.1 q.1.2.2 q.2.2
  have positive (q : Ω.ι) : 0 < lam q.1.1 :=
    (periodQuadricScales_spec (hΘPos q.1.1) (good₀ q.1.1).s_pos).2.1
  let high (q : Ω.ι) := smoothTableauLowRank (p q.1.1) (cols₀ q.1.1) (T q.1.1) (one q.1.1) (x q.1.1)
    (e q.1.1) (f q.1.1) (part q.1.1) (lam q.1.1) (d q).1 (d q).2.1 (d q).2.2 (pieces q.1.1) (ρ q.1.1)
  have hHigh : Feas Ω (fun _ => baseAns cs) high :=
    smoothTableauLowRank_feas (Γ := Ω) (hg := fun q => hg q.1.1) cs (fun q => hz q.1.1) (fun q => hBasis q.1.1)
      (fun q => cols q.1.1) (fun q => short q.1.1) (fun q => hTable q.1.1) (fun q => hOne q.1.1) (fun q => U q.1.1) (fun q => v₀ q.1.1) (fun q => hjMin q.1.1)
      (fun q => hxU q.1.1) positive (fun q v => (bounds q v).1) (fun q v => (bounds q v).2)
      hp.weaken.weaken hN.weaken.weaken hn.weaken.weaken hδ.weaken.weaken hg'.weaken.weaken hj.weaken.weaken roomBound.weaken.weaken
      hBatch.weaken.weaken hCols.weaken.weaken hT.weaken.weaken ho.weaken.weaken hx.weaken.weaken hLam.weaken.weaken hd.fst hd.snd.fst hd.snd.snd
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
    let data := smoothQuadricPreparedData (Θ i) (T i) (one i) (x i)
      (e i) (f i) (part i) (m₀ i).s χ η
    let stage := smoothTableauLowRank (p i) (cols₀ i) (T i) (one i) (x i) (e i) (f i) (part i)
      (lam i) data.1 data.2.1 data.2.2 (pieces i) (ρ i)
    (Alg.tries 3 stage).bind fun o => Alg.step [] (o.map fun b => (χ,b))
  change Feas Γ (fun _ => baseAns cs) fun i => (first i).andThen fun χ =>
    (low i χ).andThen (finish i χ)
  exact hFirst.andThen (hLow.andThen finishing)

end PrimeFiltration
