import PrimeFiltration.PeriodSchedulerPiecesCost
import PrimeFiltration.PeriodSchedulerThetaCost
import PrimeFiltration.SmoothTotientImprovementOuterFeas
import PrimeFiltration.SmoothTotientSchedulerImprovement
import PrimeFiltration.SmoothTotientSchedulerSettingCost
import PrimeFiltration.PeriodTidyImprovement

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Square QL.Descent Matrix Module NumberField OneField

set_option maxHeartbeats 7200000 in
theorem smoothSchedulerImprovementRaw_feas {Γ : Ctx} {cap p n δ g j : Γ.ι → ℕ} [∀ i, NeZero (p i)] {η : Γ.ι → ℚ}
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i+1) (δ i)}
    {init : ∀ i, WrittenNormalizedMajorant (n i+1) (writtenShapeRank ((2*j i) • ω (δ i) (g i)))}
    {children : ∀ i (a : Pset (δ i) (g i) (j i)), WrittenNormalizedMajorant
      (n i+1) (writtenShapeRank (nuOf (g i) (2*j i) a.1))}
    {planeScale target : Γ.ι → ℚ} {laws : ∀ i, Laws (writtenPlaneSig (n i+1))} {failure : Γ.ι → ℝ}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B₀ : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB₀ : ∀ i j, (B₀ i j : F i) = θ i j)
    {D₀ : ∀ i, Matrix (Fin ((hz i).powerBasis ℚ).dim) (Fin (n i+1)) ℚ}
    (cols : ∀ i j, (D₀ i).col j = ((hz i).powerBasis ℚ).basis.equivFun ((B₀ i j : F i) : K i))
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ)) (degree : ∀ i, n i+1 ≤ p i)
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {one : ∀ i, Fin (n i+1) → ℚ}
    (hT : ∀ i, IsMultiplicationTable (θ i) (T i))
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (primePowerCalibration (cap i) (p i) (n i+1), δ i, η i))
    (space : Roomy Γ δ fun i => (setting (ok i)).D)
    (hc : PolyU Γ cap) (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hη : Poly Γ η)
    (hg' : Poly Γ g) (hj : PolyU Γ j)
    (hD₀ : Poly Γ D₀) (hDim : PolyU Γ fun i => ((hz i).powerBasis ℚ).dim)
    (hTable : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hinit : Poly Γ init) (hchildren : Poly Γ children) (hTarget : Poly Γ target) (hScale : Poly Γ planeScale)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i))
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i)) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i))
        (primePowerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    let P i := setting (ok i)
    let Q i := primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i)
    let row (i) (v : Place (F i)) : ∑ j, |v (θ i j)| ≤ (((n i+1)*p i : ℕ) : ℝ) :=
      (Finset.sum_le_sum (fun j _ => short i v j)).trans_eq (by simp [Nat.cast_mul])
    let X i := tableComputedShapeModel (P i) (m₁ := (n i+1)*p i) rfl (row i)
      (B₀ i) (hB₀ i) (hT i) (one i) (hOne i) (U i) (x i) (enc i) (v₀ i)
    ∀ (valid : ∀ i, (X i).DescOk ⟨(g i,j i),init i,children i,target i⟩),
      Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) fun i =>
        smoothSchedulerImprovementRaw (show g i ∈ Set.Ioo 0 (δ i) from ⟨(valid i).pos,(valid i).lt⟩)
          (p i) (Q i) (D₀ i) (T i) (one i) (x i) (planeScale i) (target i) (init i) (children i) := by
  intro P Q row X valid
  have hn' := hn.un_succ
  let hg (i : Γ.ι) : g i ∈ Set.Ioo 0 (δ i) := ⟨(valid i).pos,(valid i).lt⟩
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f i := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
  let α i := AlphaEven (hg i) (2*j i)
  let part (i : Γ.ι) (a : α i) := Enumeration.equiv (SST a.1.nu)
  let forms (i : Γ.ι) (a : α i) := periodSchedulerPieces (hg i) (children i) a
  let major (i : Γ.ι) (a : α i) := (decodeWeylMajorant (θ i) ⟨a.1.nu,forms i a⟩).2
  let W (i : Γ.ι) (a : α i) := ((forms i a).1,(forms i a).2.1)
  let D i := periodSchedulerSamplingRank (n i+1) (δ i) (P i).D
  have roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)) :=
    space.of_le fun i => room_mono _ (Nat.mul_le_mul_left 2 (valid i).le)
  have nf (i : Γ.ι) : finrank ℚ (F i) = n i+1 := by simpa using finrank_eq_card_basis (θ i)
  have both i := smoothCallTheta_budget (g := g i) (NeZero.pos (p i)) (Nat.succ_pos (n i))
    (degree i) (ok i) (valid i).four_le (valid i).le
  have budget i := (both i).1
  have hN := primePowerCalibration_poly hc hp.toPoly hn'
  obtain ⟨_,_,_,hq₀⟩ := smoothSchedulerSetting_poly hN hδ hη ok space
  have hQ : PolyU Γ Q := hq₀.un_div (QL.Poly.const 2)
  have batch := smoothSchedulerBatch_poly hn' hδ hg' hj (fun i => (hg i).2.le) hQ.bd fun i => by
    have lb : (1 : ℝ) ≤ tableauRoundCount (writtenShapeRank ((2*j i) • ω (δ i) (g i))) (cLow (δ i)) := by
      exact_mod_cast (Nat.succ_pos _)
    exact (by nlinarith [mul_le_mul_of_nonneg_right lb (sq_nonneg
      (sketchBatchSize (n i+1) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i)) : ℝ))] :
      _ ≤ _).trans (budget i).sketch
  have ref i := (budget i).rounding
  have shape i := (budget i).shape
  have count i := (both i).2
  have tail i := (budget i).tail
  have quality i : 6 * tableauRoundCount (writtenShapeRank ((2*j i) • ω (δ i) (g i))) (cLow (δ i)) *
      sketchBatchSize (n i+1) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i))^2 + 1 ≤ Q i := by
    exact_mod_cast (budget i).sketch
  have child i := tableSchedulerPieces_spec (P i) rfl (row i) (B₀ i) (hB₀ i)
    (hT i) (one i) (hOne i) (U i) (x i) (enc i) (v₀ i) (hg i)
    (init i) (children i) (target i) (valid i)
  have φ (i : Γ.ι) (a : α i) (_ : a ≠ ⊥) :
      (W i a).1.map (θ i).equivFun.symm = (major i a).φ.submatrix (part i a) (part i a) := by
    ext u v
    simp [W,major,part,decodeWeylMajorant,decodeTableauForm]
  have G (i : Γ.ι) (a : α i) (_ : a ≠ ⊥) :
      (W i a).2.map (θ i).equivFun.symm = (major i a).G.submatrix (part i a) (part i a) := by
    ext u v
    simp [W,major,part,decodeWeylMajorant,decodeTableauForm]
  have dim i : writtenShapeRank ((2*j i) • ω (δ i) (g i))*(n i+1) ≤ D i :=
    periodSchedulerSamplingRank_le (ν := (2*j i) • ω (δ i) (g i)) (D := (P i).D) (by
      rw [cols_smul, cols_ω (hg i).1 (hg i).2.le, mul_one]
      exact (valid i).le.trans (by omega))
  have subDim (i : Γ.ι) (a : α i) (_ : a ≠ ⊥) :
      writtenShapeRank a.1.nu*(n i+1) ≤ D i :=
    periodSchedulerSamplingRank_le (ν := a.1.nu) (D := (P i).D)
      ((cols_nuOf_le (hg i).1 (hg i).2 a.1.mem).trans (by
        have h : 2*j i ≤ (P i).D := (valid i).le
        omega))
  have hjMin (i : Γ.ι) : 2 ≤ j i := by have h := (valid i).four_le; change 4 ≤ 2*j i at h; omega
  have tpos (i : Γ.ι) : 0 < target i := Rat.cast_pos.1 (valid i).pow.pos
  have hStop := (hQ.toPoly.rat_natCast.rat_pow (Poly.un_const 22)).rat_mul hTarget
  have hAttempts := periodImprovementOuterAttempts_poly hinit.snd.snd hStop
  have hForms := periodSchedulerPieces_poly (hg := hg) hn' hδ hg' hj roomBound hchildren
  have hα := PolyEnum.alphaEven (hg := hg) hδ hg' ((Poly.un_const 2).un_mul hj) roomBound
  have readForms : Poly (Γ.all α) fun u => forms u.1 u.2.1 := hForms.weaken.app Poly.var
  have hW : Poly Γ W := Poly.lam hα (readForms.fst.mk readForms.snd.fst)
  have hM : Poly Γ fun i a => (major i a).s := Poly.lam hα readForms.snd.snd
  exact smoothImprovementOuter_feas (hg := hg) cs power hz hB₀ cols
    (fun i v j => by rw [hB₀]; exact short i v j)
    (fun i v => by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using row i v)
    hT hOne U v₀ hjMin enc tpos
    (fun i => (valid i).maj) major (fun i => (child i).1) φ G dim subDim (fun i => (child i).2)
    (fun i => by rw [nf i]; exact ref i) (fun i => by rw [nf i]; exact shape i) quality
    lo hi (fun i => primePowerCallTheta_pow (ok i))
    count (fun i => by rw [nf i]; exact tail i)
    laws failure plane accurate hAttempts hp hDim hn' hδ hg' hj hQ.toPoly roomBound batch hD₀ hTable ho hx hScale hTarget hinit hW hM

end PrimeFiltration
