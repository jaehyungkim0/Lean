import PrimeFiltration.PeriodSchedulerPiecesCost
import PrimeFiltration.PeriodSchedulerThetaCost
import PrimeFiltration.PeriodImprovementOuterFeas
import PrimeFiltration.PeriodTidyImprovement

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Square QL.Descent Matrix Module NumberField

set_option maxHeartbeats 7200000 in
theorem periodSchedulerImprovementRaw_feas {Γ : Ctx} {p n δ g j : Γ.ι → ℕ} {η : Γ.ι → ℚ}
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {init : ∀ i, WrittenNormalizedMajorant (n i) (writtenShapeRank ((2*j i) • ω (δ i) (g i)))}
    {children : ∀ i (a : Pset (δ i) (g i) (j i)), WrittenNormalizedMajorant
      (n i) (writtenShapeRank (nuOf (g i) (2*j i) a.1))}
    {planeScale target : Γ.ι → ℚ} {laws : ∀ i, Laws (writtenPlaneSig (n i))} {failure : Γ.ι → ℝ}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (F i) (K i))
    (realField : ∀ i (w : F i →+* ℂ), ∃ v : F i →+* ℝ, w = Complex.ofRealHom.comp v)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i), δ i, η i))
    (space : Roomy Γ δ fun i => (periodSchedulerSetting (ok i)).D)
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hη : Poly Γ η)
    (hg' : Poly Γ g) (hj : PolyU Γ j)
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x)
    (hinit : Poly Γ init) (hchildren : Poly Γ children) (hTarget : Poly Γ target) (hScale : Poly Γ planeScale)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ periodSchedulerCallTheta (p i) (n i) (δ i) (η i))
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (periodSchedulerCallTheta (p i) (n i) (δ i) (η i)) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (periodSchedulerCallTheta (p i) (n i) (δ i) (η i))
        (periodSchedulerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    let P i := periodSchedulerSetting (ok i)
    let Q i := periodSchedulerCallTheta (p i) (n i) (δ i) (η i)
    let X i := periodComputedShapeModel (P i) (periodSchedulerSetting_cQ (ok i)) (hz i)
      (pres i) (size i) (realField i) (U i) (x i) (enc i) (v₀ i)
    ∀ (valid : ∀ i, (X i).DescOk ⟨(g i,j i),init i,children i,target i⟩),
      Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
        periodSchedulerImprovementRaw (show g i ∈ Set.Ioo 0 (δ i) from ⟨(valid i).pos,(valid i).lt⟩)
          (p i) (Q i) (writeCells (A i)) (x i) (planeScale i) (target i) (init i) (children i) := by
  intro P Q X valid
  let hg (i : Γ.ι) : g i ∈ Set.Ioo 0 (δ i) := ⟨(valid i).pos,(valid i).lt⟩
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f i := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
  let α i := AlphaEven (hg i) (2*j i)
  let part (i : Γ.ι) (a : α i) := Enumeration.equiv (SST a.1.nu)
  let forms (i : Γ.ι) (a : α i) := periodSchedulerPieces (hg i) (children i) a
  let major (i : Γ.ι) (a : α i) := (decodeWeylMajorant (θ i) ⟨a.1.nu,forms i a⟩).2
  let W (i : Γ.ι) (a : α i) := ((forms i a).1,(forms i a).2.1)
  let D i := periodSchedulerSamplingRank (n i) (δ i) (P i).D
  have roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)) :=
    space.of_le fun i => room_mono _ (Nat.mul_le_mul_left 2 (valid i).le)
  have hp0 (i : Γ.ι) : 0 < p i := (Fact.out : (p i).Prime).pos
  have hn0 (i : Γ.ι) : 0 < n i := by
    rw [← Fintype.card_fin (n i), ← finrank_eq_card_basis (θ i)]
    exact finrank_pos
  have nf (i : Γ.ι) : finrank ℚ (F i) = n i := by simpa using finrank_eq_card_basis (θ i)
  have budget i := periodSchedulerCallTheta_budget (g := g i) (ok i) (hp0 i) (hn0 i) (valid i).four_le (valid i).le
  have batch := periodSchedulerBatch_poly hp.bd hn hδ hg' hj ok space hp0 hn0
    (fun i => (hg i).2.le) (fun i => (valid i).four_le) (fun i => (valid i).le)
  have ref i := (budget i).rounding
  have shape i := (budget i).shape
  have count i := (budget i).count
  have tail i := (budget i).tail
  have quality i : 6 * tableauRoundCount (writtenShapeRank ((2*j i) • ω (δ i) (g i))) (cLow (δ i)) *
      sketchBatchSize (n i) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i))^2 + 1 ≤ Q i := by
    exact_mod_cast (budget i).sketch
  have child i := periodSchedulerPieces_spec (P i) (periodSchedulerSetting_cQ (ok i))
    (hz i) (pres i) (size i) (realField i) (U i) (x i) (enc i) (v₀ i) (hg i)
    (init i) (children i) (target i) (valid i)
  have φ (i : Γ.ι) (a : α i) (_ : a ≠ ⊥) :
      (W i a).1.map (θ i).equivFun.symm = (major i a).φ.submatrix (part i a) (part i a) := by
    ext u v
    simp [W,major,part,decodeWeylMajorant,decodeTableauForm]
  have G (i : Γ.ι) (a : α i) (_ : a ≠ ⊥) :
      (W i a).2.map (θ i).equivFun.symm = (major i a).G.submatrix (part i a) (part i a) := by
    ext u v
    simp [W,major,part,decodeWeylMajorant,decodeTableauForm]
  have dim i : writtenShapeRank ((2*j i) • ω (δ i) (g i))*n i ≤ D i :=
    periodSchedulerSamplingRank_le (D := (P i).D) (by
      rw [cols_smul, cols_ω (hg i).1 (hg i).2.le, mul_one]
      exact (valid i).le.trans (by omega))
  have subDim (i : Γ.ι) (a : α i) (_ : a ≠ ⊥) :
      writtenShapeRank a.1.nu*n i ≤ D i :=
    periodSchedulerSamplingRank_le (D := (P i).D)
      ((cols_nuOf_le (hg i).1 (hg i).2 a.1.mem).trans (by
        have h : 2*j i ≤ (P i).D := (valid i).le
        omega))
  have hjMin (i : Γ.ι) : 2 ≤ j i := by have h := (valid i).four_le; change 4 ≤ 2*j i at h; omega
  have tpos (i : Γ.ι) : 0 < target i := Rat.cast_pos.1 (valid i).pow.pos
  obtain ⟨_,_,_,hq₀⟩ := periodSchedulerSetting_poly hp hn hδ hη ok space
  have hQ : Poly Γ Q := periodSchedulerCallTheta_poly hq₀
  have hStop := (hQ.rat_natCast.rat_pow (Poly.un_const 22)).rat_mul hTarget
  have hAttempts := periodImprovementOuterAttempts_poly hinit.snd.snd hStop
  have hForms := periodSchedulerPieces_poly (hg := hg) hn hδ hg' hj roomBound hchildren
  have hα := PolyEnum.alphaEven (hg := hg) hδ hg' ((Poly.un_const 2).un_mul hj) roomBound
  have readForms : Poly (Γ.all α) fun u => forms u.1 u.2.1 := hForms.weaken.app Poly.var
  have hW : Poly Γ W := Poly.lam hα (readForms.fst.mk readForms.snd.fst)
  have hM : Poly Γ fun i a => (major i a).s := Poly.lam hα readForms.snd.snd
  exact writtenImprovementOuter_feas (hg := hg) cs power hz pres size realField U v₀ hjMin enc tpos
    (fun i => (valid i).maj) major (fun i => (child i).1) φ G dim subDim (fun i => (child i).2)
    (fun i => by rw [nf i]; exact ref i) (fun i => by rw [nf i]; exact shape i) quality
    lo hi (fun i => periodSchedulerCallTheta_pow (ok i))
    (fun i => by rw [nf i]; exact count i) (fun i => by rw [nf i]; exact tail i)
    laws failure plane accurate hAttempts hp.toPoly hn hδ hg' hj hQ roomBound batch hCells hx hScale hTarget hinit hW hM

end PrimeFiltration.OneField
