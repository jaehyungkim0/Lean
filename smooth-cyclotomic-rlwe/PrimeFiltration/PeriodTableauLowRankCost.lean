import PrimeFiltration.PeriodTableauLowRankSpec
import PrimeFiltration.PeriodTableauTerminalCost
import PrimeFiltration.PeriodTableauUniformLoopFeas

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module NumberField
open scoped MatrixOrder

private abbrev lowBatch (n δ g j : ℕ) := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)

theorem tableauBatch_poly {Γ : Ctx} {n δ g j : Γ.ι → ℕ}
    (hn : Poly Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : Poly Γ j)
    (hg : ∀ i, g i ≤ δ i) :
    Poly Γ fun i => lowBatch (n i) (δ i) (g i) (j i) := by
  have t : PolyU Γ fun i => tg (δ i) (g i) := (PolyU.of_le hg' hδ hg).un_mul (hδ.un_sub_nat hg')
  have exponent := (Poly.un_const 8).un_mul (hδ.un_pow 2)
  have upper : Poly Γ fun i => nZ (δ i) (2*j i) :=
    (hδ.toPoly.nat_mul ((Poly.const 2).nat_mul hj)).nat_pow exponent
  have c : Poly Γ fun i => cLow (δ i) := (Poly.const 2).nat_pow ((Poly.un_const 10).un_mul (hδ.un_pow 2))
  exact sketchBatchSize_poly hn ((Poly.const 3).nat_mul upper) t c

theorem tableauRoundCount_poly {Γ : Ctx} {r c : Γ.ι → ℕ} (hr : Poly Γ r) (hc : Poly Γ c) :
    PolyU Γ fun i => tableauRoundCount (r i) (c i) :=
  (((Poly.const 48).nat_mul hr).nat_mul (hc.nat_add (Poly.const 1))).un_log2.un_succ

theorem tableauShift_poly {Γ : Ctx} {r : Γ.ι → ℕ} {lam : Γ.ι → ℚ} (hr : Poly Γ r) (hLam : Poly Γ lam) :
    Poly Γ fun i => tableauShift (lam i) (r i) :=
  hLam.rat_div ((Poly.const (16 : ℚ)).rat_mul hr.rat_natCast)

theorem writtenTableauShiftedForm_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {lam : Γ.ι → ℚ} {H K : ∀ i, WrittenCovariance (n := n i) (r := r i)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hLam : Poly Γ lam) (hH : Poly Γ H) (hK : Poly Γ K) :
    Poly Γ fun i => writtenTableauShiftedForm (lam i) (H i) (K i) := by
  let er := PolyEnum.fin hr
  let Δ := ((Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)).all fun q => Fin (n q.1.1)
  have i : Poly Δ fun q => q.1.1.2.1 := Poly.var.weaken.weaken
  have j : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have a : Poly Δ fun q => q.2.1 := Poly.var
  have atEntry {M : ∀ i, WrittenCovariance (n := n i) (r := r i)} (hM : Poly Γ M) :
      Poly Δ fun q => M q.1.1.1 q.1.1.2.1 q.1.2.1 q.2.1 :=
    ((hM.weaken.weaken.weaken.app i).app j).app a
  have scale := (Poly.const (3 : ℚ)).rat_mul (tableauShift_poly hr.toPoly hLam)
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam (PolyEnum.fin hn).weaken.weaken
  simp only [writtenTableauShiftedForm, Matrix.sub_apply, Matrix.smul_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  exact (atEntry hK).rat_sub (scale.weaken.weaken.weaken.rat_mul (atEntry hH))

variable {Γ : Ctx} {p n δ g j : Γ.ι → ℕ} {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}
  {K₀ : Γ.ι → Type} [∀ i, Field (K₀ i)] [∀ i, NumberField (K₀ i)]
  [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K₀ i)]
  {ζ : ∀ i, K₀ i} {E : ∀ i, IntermediateField ℚ (K₀ i)} [∀ i, IsTotallyReal (E i)]
  {θ : ∀ i, Basis (Fin (n i)) ℚ (E i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
  [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

private abbrev α (i : Γ.ι) := AlphaEven (hg i) (2*j i)
private noncomputable abbrev r (i : Γ.ι) := Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))
private noncomputable abbrev s (i : Γ.ι) (a : α (hg := hg) (j := j) i) := Enumeration.card (SST a.1.nu)
private noncomputable abbrev e (i : Γ.ι) := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
private noncomputable abbrev cov (i : Γ.ι) := WrittenCovariance (n := n i) (r := r (δ := δ) (g := g) (j := j) i)

set_option maxHeartbeats 1400000 in
/-- Feasibility of the exact combined and amplified written low-rank
program, uniformly in the minor size under the room and batch bounds. -/
theorem writtenTableauLowRank_feas (cs : ℕ)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (pres : ∀ i, IsPeriodPresentation (ζ i) (E i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (E i) (K₀ i))
    (realField : ∀ i (w : E i →+* ℂ), ∃ v : E i →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : ∀ i, LatData (E i) (Fin (δ i))) (v₀ : ∀ i, Place (E i)) (hjMin : ∀ i, 2 ≤ j i)
    {x : ∀ i, WrittenLattice (n i) (δ i)} (hxU : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    {lam : Γ.ι → ℚ} (hPos : ∀ i, 0 < lam i)
    {F Ψ K : ∀ i, cov (n := n) (δ := δ) (g := g) (j := j) i}
    (lo : ∀ i (v : Place (E i)), ((lam i : ℝ)/2) • (calculus (U i) (hg i) (j i)).L.T.map v ≤
      (decodeTableauForm (θ i) (e (δ := δ) (g := g) (j := j) i) (K i)).map v)
    (hi : ∀ i (v : Place (E i)), (decodeTableauForm (θ i) (e (δ := δ) (g := g) (j := j) i) (K i)).map v ≤
      (2*(lam i : ℝ)) • (calculus (U i) (hg i) (j i)).L.T.map v)
    {G : ∀ i, WrittenTableauMajorants (n i) (s (hg := hg) (j := j) i)}
    {ρ : ∀ i, α (hg := hg) (j := j) i → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hBatch : PolyU Γ fun i => lowBatch (n i) (δ i) (g i) (j i))
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x)
    (hLam : Poly Γ lam) (hF : Poly Γ F) (hΨ : Poly Γ Ψ) (hK : Poly Γ K)
    (hG : Poly Γ G) (hρ : Poly Γ ρ) :
    Feas Γ (fun _ => baseAns cs) fun i => writtenTableauLowRank (p i) (writeCells (A i)) (x i)
      (e (δ := δ) (g := g) (j := j) i) (Enumeration.equiv (SST (j i • ω (δ i) (g i))))
      (fun a => Enumeration.equiv (SST a.1.nu)) (lam i) (F i) (Ψ i) (K i) (G i) (ρ i) := by
  let width := r (δ := δ) (g := g) (j := j)
  let upper := e (δ := δ) (g := g) (j := j)
  let half i := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
  let T i := periodMultiplicationTable (p i) (readPeriodCells (n i) (writeCells (A i)))
  let H i := writtenWeylMetric (T i) (x i).2 ((2*j i) • ω (δ i) (g i)) (upper i)
  let K₁ i := writtenTableauShiftedForm (lam i) (H i) (K i)
  let b (i : Γ.ι) := 3*lam i
  let R i := tableauRoundCount (width i) (cLow (δ i))
  let σ i := tableauShift (lam i) (width i)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let frame := (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base
  have hr : PolyU Γ width := frame.enum.enumCard
  have ht : PolyU Γ fun i => tg (δ i) (g i) :=
    (PolyU.of_le hg' hδ (fun i => (hg i).2.le)).un_mul (hδ.un_sub_nat hg')
  have hc : Poly Γ fun i => cLow (δ i) := (Poly.const 2).nat_pow ((Poly.un_const 10).un_mul (hδ.un_pow 2))
  have hb : Poly Γ b := (Poly.const (3 : ℚ)).rat_mul hLam
  have hR : PolyU Γ R := tableauRoundCount_poly hr.toPoly hc
  have hσ : Poly Γ σ := tableauShift_poly hr.toPoly hLam
  have hT : Poly Γ T := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have hH : Poly Γ H := writtenWeylMetric_poly hn hδ frame hT hx.snd
  have hK₁ : Poly Γ K₁ := writtenTableauShiftedForm_poly hn hr hLam hH hK
  have hbPos (i : Γ.ι) : 0 < b i := mul_pos (by norm_num) (hPos i)
  have bounds (i : Γ.ι) (v : Place (E i)) :
      ((b i : ℝ)/12) • (calculus (U i) (hg i) (j i)).L.T.map v ≤
        (decodeTableauForm (θ i) (upper i) (K₁ i)).map v ∧
      (decodeTableauForm (θ i) (upper i) (K₁ i)).map v ≤
        (2*(b i : ℝ)/3) • (calculus (U i) (hg i) (j i)).L.T.map v := by
    have metric : (H i).map (θ i).equivFun.symm =
        (calculus (U i) (hg i) (j i)).L.T.submatrix (upper i) (upper i) := by
      have eq := writtenWeylMetric_eq (hz i) (pres i) (size i) (x i).2
        ((2*j i) • ω (δ i) (g i)) (upper i)
      dsimp only at eq
      rw [writtenLatDataMetric_eq (x i) (U i) (hxU i) (v₀ i)] at eq
      dsimp only [H, T]
      rw [readPeriodCells_write]
      exact eq
    exact writtenTableauShiftedForm_between (θ i) (upper i) (lam i) (hPos i)
      ((upper i).symm (ssTop _)).pos (H i) (K i) metric
      ((calculus (U i) (hg i) (j i)).L.totPos) v (lo i v) (hi i v)
  let low i := tableauHistoryLoop (p i) (b i) (writeCells (A i)) (x i) (hg i) (upper i) (half i) (K₁ i) (R i)
  have hLow : Feas Γ (fun _ => baseAns cs) low :=
    tableauHistoryLoop_uniform_feas cs hz pres size realField hxU v₀ hg hjMin hbPos
      (fun i v => (bounds i v).1) (fun i v => (bounds i v).2) hp hn hδ hg' hj ht hc hBatch
      roomBound hb hCells hx hK₁ hR
  let Δ := Γ.ext (fun i => WrittenCovarianceHistory (n i) (width i))
    fun i hist => (low i).Out (baseAns cs) (some hist)
  have hHist : Poly Δ fun q => q.2.1 := Poly.var
  have hTerminal := writtenTableauTerminalAlg_feas (Γ := Δ) (hg := fun q => hg q.1) (fun q => K₀ q.1) cs
    (fun q => hz q.1) (fun q => pres q.1) (fun q => size q.1) (fun q => U q.1) (fun q => hjMin q.1)
    hp.weaken hn.weaken hδ.weaken hg'.weaken hj.weaken roomBound.weaken hBatch.toPoly.weaken hCells.weaken
    hx.weaken hσ.weaken hF.weaken hΨ.weaken hK₁.weaken hHist hG.weaken hρ.weaken
  unfold writtenTableauLowRank writtenTableauLowRankTrial
  exact Feas.tries (Poly.un_const 3) (hLow.andThen hTerminal)

end PrimeFiltration.OneField
