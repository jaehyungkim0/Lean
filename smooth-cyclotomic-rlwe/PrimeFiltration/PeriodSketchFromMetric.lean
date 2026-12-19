import PrimeFiltration.PeriodMetricCaps
import PrimeFiltration.PeriodSketchSlack

namespace PrimeFiltration.OneField
open QL QL.Descent Module NumberField Matrix ProbabilityTheory
open scoped MatrixOrder

/-- A written sketch trial with its count, cutoff, mesh and precision
computed from the written comparison metric and calculus parameters. -/
noncomputable def computedSketchTrial {n r : ℕ} (p Z t c : ℕ) (b : ℚ) (cells : List (List ℕ))
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Σ L : ℕ, (Fin (sketchBatchSize n (3*Z) t c) → Fin L → Bool) →
      Fin (sketchBatchSize n (3*Z) t c) → Fin r → Fin n → ℚ :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let (G,M) := periodMetricCaps p b T U
  let q := sketchBudgetExponent p n r G M (sketchRoundLoss (sketchBatchSize n (3*Z) t c) t c b)
  precisionPeriodTrial p q (2^q) (sketchBatchSize n (3*Z) t c) cells B

/-- The exact acceptance predicate for the computed trial. -/
noncomputable def computedSketchAccept {n r u : ℕ} (p Z t c : ℕ) (b : ℚ) (cells : List (List ℕ))
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (V : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (rows : Fin (sketchBatchSize n (3*Z) t c) → Fin r → Fin n → ℚ) : Prop :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  periodSketchAccept T P L B ((b/2^5 : ℚ) • U) (sketchBound (sketchBatchSize n (3*Z) t c) b • V) rows

theorem computedSketchTrial_poly {Γ : Ctx} {p n r Z t c : Γ.ι → ℕ} {b : Γ.ι → ℚ}
    {cells : Γ.ι → List (List ℕ)}
    {B U : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {bits : ∀ i, Fin (sketchBatchSize (n i) (3*Z i) (t i) (c i)) →
        Fin (inputFactors (p i) (cells i) (B i)).length → Bool}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hr : PolyU Γ r) (ht : PolyU Γ t) (hc : Poly Γ c)
    (hs : PolyU Γ fun i => sketchBatchSize (n i) (3*Z i) (t i) (c i))
    (hb : Poly Γ b) (hCells : Poly Γ cells) (hB : Poly Γ B) (hU : Poly Γ U) (hbits : Poly Γ bits) :
    Poly Γ fun i => (computedSketchTrial (p i) (Z i) (t i) (c i) (b i) (cells i) (B i) (U i)).2 (bits i) := by
  have table := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have caps := periodMetricCaps_poly hp hb hn hr table hU
  have loss := sketchRoundLoss_poly hs.toPoly ht hc hb
  have q := sketchBudgetExponent_poly hp hn.toPoly hr.toPoly caps.fst caps.snd loss
  exact precisionPeriodTrial_poly hp hn hr q ((Poly.const 2).nat_pow q) hs hCells hB hbits

private theorem scaleWrittenMatrix_poly {Γ : Ctx} {n r : Γ.ι → ℕ} {a : Γ.ι → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (ha : Poly Γ a) (hB : Poly Γ B) : Poly Γ fun i => a i • B i := by
  apply Poly.lam hr
  apply Poly.lam hr.weaken
  apply Poly.lam hn.weaken.weaken
  simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  poly

theorem computedSketchAccept_poly {Γ : Ctx} {p n r u Z t c : Γ.ι → ℕ} {b : Γ.ι → ℚ}
    {cells : Γ.ι → List (List ℕ)}
    {B U : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {V : ∀ i, Matrix (Fin (u i)) (Fin (u i)) (Fin (n i) → ℚ)}
    {P : ∀ i, Matrix (Fin (r i) × Fin (r i)) (Fin (r i) × Fin (r i)) (Fin (n i) → ℚ)}
    {L : ∀ i, Matrix (Fin (u i) × Fin (u i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {rows : ∀ i, Fin (sketchBatchSize (n i) (3*Z i) (t i) (c i)) → Fin (r i) → Fin (n i) → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n)
    (hr : PolyEnum Γ fun i => Fin (r i)) (hu : PolyEnum Γ fun i => Fin (u i))
    (hs : PolyU Γ fun i => sketchBatchSize (n i) (3*Z i) (t i) (c i))
    (hb : Poly Γ b) (hCells : Poly Γ cells) (hP : Poly Γ P) (hL : Poly Γ L)
    (hB : Poly Γ B) (hU : Poly Γ U) (hV : Poly Γ V) (hRows : Poly Γ rows) :
    Poly Γ fun i => computedSketchAccept (p i) (Z i) (t i) (c i) (b i) (cells i)
      (P i) (L i) (B i) (U i) (V i) (rows i) := by
  have table := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have en := PolyEnum.fin hn
  exact periodSketchAccept_poly en hr hu hs table hP hL hB
    (scaleWrittenMatrix_poly en hr (hb.rat_div (Poly.const (2^5 : ℚ))) hU)
    (scaleWrittenMatrix_poly en hu (sketchBound_poly hs.toPoly hb) hV) hRows

variable {p n r u d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    {α : Type} {ι : α → Type} [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (ι a)]

set_option maxHeartbeats 1200000 in
/-- Given the encoded comparison metrics and a valid descent calculus,
the computed trial passes the exact tests with probability at least one
half using its own numerical budgets. -/
theorem computedSketch_reject_half
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : Place F) (C : Calculus F (Fin r) (Fin u) (Fin d) α ι) (valid : C.Valid)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (V : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (b : ℚ) (hb : 0 < b)
    (project : (P.map θ.equivFun.symm)ᵀ = C.projMat)
    (lift : ∀ x : Fin r → F, Matrix.ofPairs (L.map θ.equivFun.symm *ᵥ x) = C.lift₀ x)
    (metric : U.map θ.equivFun.symm = C.L.T) (liftMetric : V.map θ.equivFun.symm = C.L'.T)
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef)
    (upper : ∀ v : Place F, ((B.map θ.equivFun.symm).map v) ≤ (b : ℝ) • C.L.T.map v) :
    let s := sketchBatchSize n (3*C.nZ) C.t C.cStar
    let trial := computedSketchTrial p C.nZ C.t C.cStar b (writeCells A) B U
    (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob {bits |
      ¬ computedSketchAccept p C.nZ C.t C.cStar b (writeCells A) P L B U V (trial.2 bits)} ≤ 1/2 := by
  let s := sketchBatchSize n (3*C.nZ) C.t C.cStar
  let ρ := sketchBound s b
  let loss := sketchRoundLoss s C.t C.cStar b
  let H := √((s : ℝ)*(b : ℝ)) / 2^(C.t+2)
  let ε := (128*((C.cStar : ℝ)+1))⁻¹
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let caps := periodMetricCaps p b T U
  let cap := (b/2^5 : ℚ) • U
  let liftCap := ρ • V
  have pos (v : Place F) : ((U.map θ.equivFun.symm).map v).PosDef := by rw [metric]; exact C.L.totPos v
  obtain ⟨g0, m0, diag, coord⟩ := periodMetricCaps_spec hz pres size realField U pos b hb.le
  have br : (0 : ℝ) < b := Rat.cast_pos.2 hb
  obtain ⟨hs, hH, hε, e4, row, batch⟩ := sketchBatchSize_spec n (3*C.nZ) C.t C.cStar br
  obtain ⟨ld, _, capOK, tolOK⟩ := sketchRoundLoss_spec C.t C.cStar hs hb
  have projectCap : cap.map θ.equivFun.symm = ((b/2^5 : ℚ) : F) • C.L.T := by
    rw [← metric]
    apply Matrix.ext
    intro i j
    simp only [cap, Matrix.map_apply, Matrix.smul_apply]
    rw [map_smul]
    exact (Rat.cast_smul_eq_qsmul F _ _).symm
  have liftCap_eq : liftCap.map θ.equivFun.symm = (ρ : F) • C.L'.T := by
    rw [← liftMetric]
    apply Matrix.ext
    intro i j
    simp only [liftCap, Matrix.map_apply, Matrix.smul_apply]
    rw [map_smul]
    exact (Rat.cast_smul_eq_qsmul F _ _).symm
  have diag' (v : Place F) (j : Fin r) : (b : ℝ) * (C.L.T.map v) j j ≤ (caps.1 : ℝ) := by
    rw [← metric]
    exact diag v j
  have coord' (v : Place F) (z : Fin r → ℂ) (hz : hermitianProduct (C.L.T.map v) z = 1) :
      ∑ j, ‖z j‖ ≤ (caps.2 : ℝ) := by
    apply coord v z
    rwa [metric]
  let q := sketchBudgetExponent p n r caps.1 caps.2 loss
  let trial := precisionPeriodTrial p q (2^q) s (writeCells A) B
  have result : (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob
      {bits | ¬ periodSketchAccept T P L B cap liftCap (trial.2 bits)} ≤ 1/2 :=
    periodSketch_reject_half (s := s) hz pres size realField v₀ C valid P L B cap liftCap
      hs b ρ caps.1 caps.2 loss g0 m0 ld hH hb hε e4 project lift projectCap liftCap_eq psd upper
      diag' coord' capOK tolOK row batch
  have trialEq : computedSketchTrial p C.nZ C.t C.cStar b (writeCells A) B U = trial := by
    unfold computedSketchTrial
    rw [readPeriodCells_write]
  have acceptEq (rows : Fin s → Fin r → Fin n → ℚ) :
      computedSketchAccept p C.nZ C.t C.cStar b (writeCells A) P L B U V rows =
        periodSketchAccept T P L B cap liftCap rows := by
    unfold computedSketchAccept
    rw [readPeriodCells_write]
  dsimp only
  rw [trialEq]
  simpa only [acceptEq] using result

end PrimeFiltration.OneField
