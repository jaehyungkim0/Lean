import PrimeFiltration.PrimePowerMetricCaps
import PrimeFiltration.PrimePowerSketchProbability
import PrimeFiltration.PeriodSketchSlack

namespace PrimeFiltration
open QL QL.Descent Module NumberField Matrix ProbabilityTheory OneField
open scoped MatrixOrder

/-- A written sketch trial with its count, cutoff, mesh and precision
computed from the written comparison metric and calculus parameters. -/
noncomputable def primePowerComputedSketchTrial {n r : ℕ} (m Z t c : ℕ) (b : ℚ) (cells : List (List ℕ))
    (T : Fin n → Fin n → Fin n → ℚ)
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Σ L : ℕ, (Fin (sketchBatchSize n (3*Z) t c) → Fin L → Bool) →
      Fin (sketchBatchSize n (3*Z) t c) → Fin r → Fin n → ℚ :=
  let (G,M) := primePowerMetricCaps m b T U
  let q := sketchBudgetExponent m n r G M (sketchRoundLoss (sketchBatchSize n (3*Z) t c) t c b)
  primePowerPrecisionTrial m q (2^q) (sketchBatchSize n (3*Z) t c) cells T B

/-- The exact acceptance predicate for the computed trial. -/
noncomputable def primePowerComputedSketchAccept {n r u : ℕ} (Z t c : ℕ) (b : ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (V : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (rows : Fin (sketchBatchSize n (3*Z) t c) → Fin r → Fin n → ℚ) : Prop :=
  periodSketchAccept T P L B ((b/2^5 : ℚ) • U) (sketchBound (sketchBatchSize n (3*Z) t c) b • V) rows

theorem primePowerComputedSketchTrial_poly {Γ : Ctx} {m n r Z t c : Γ.ι → ℕ} {b : Γ.ι → ℚ}
    {cells : Γ.ι → List (List ℕ)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B U : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {bits : ∀ i, Fin (sketchBatchSize (n i) (3*Z i) (t i) (c i)) →
        Fin (primePowerInputFactors (T i) (B i)).length → Bool}
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hr : PolyU Γ r) (ht : PolyU Γ t) (hc : Poly Γ c)
    (hs : PolyU Γ fun i => sketchBatchSize (n i) (3*Z i) (t i) (c i))
    (hb : Poly Γ b) (hCells : Poly Γ cells) (hT : Poly Γ T) (hB : Poly Γ B) (hU : Poly Γ U) (hbits : Poly Γ bits) :
    Poly Γ fun i => (primePowerComputedSketchTrial (m i) (Z i) (t i) (c i) (b i) (cells i) (T i) (B i) (U i)).2 (bits i) := by
  have caps := primePowerMetricCaps_poly hm.toPoly hb hn hr hT hU
  have loss := sketchRoundLoss_poly hs.toPoly ht hc hb
  have q := sketchBudgetExponent_poly hm.toPoly hn.toPoly hr.toPoly caps.fst caps.snd loss
  exact primePowerPrecisionTrial_poly hm hn hr q ((Poly.const 2).nat_pow q) hs hCells hT hB hbits

private theorem scaleWrittenMatrix_poly {Γ : Ctx} {n r : Γ.ι → ℕ} {a : Γ.ι → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (ha : Poly Γ a) (hB : Poly Γ B) : Poly Γ fun i => a i • B i := by
  apply Poly.lam hr
  apply Poly.lam hr.weaken
  apply Poly.lam hn.weaken.weaken
  simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  poly

theorem primePowerComputedSketchAccept_poly {Γ : Ctx} {n r u Z t c : Γ.ι → ℕ} {b : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B U : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {V : ∀ i, Matrix (Fin (u i)) (Fin (u i)) (Fin (n i) → ℚ)}
    {P : ∀ i, Matrix (Fin (r i) × Fin (r i)) (Fin (r i) × Fin (r i)) (Fin (n i) → ℚ)}
    {L : ∀ i, Matrix (Fin (u i) × Fin (u i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {rows : ∀ i, Fin (sketchBatchSize (n i) (3*Z i) (t i) (c i)) → Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n)
    (hr : PolyEnum Γ fun i => Fin (r i)) (hu : PolyEnum Γ fun i => Fin (u i))
    (hs : PolyU Γ fun i => sketchBatchSize (n i) (3*Z i) (t i) (c i))
    (hb : Poly Γ b) (hT : Poly Γ T) (hP : Poly Γ P) (hL : Poly Γ L)
    (hB : Poly Γ B) (hU : Poly Γ U) (hV : Poly Γ V) (hRows : Poly Γ rows) :
    Poly Γ fun i => primePowerComputedSketchAccept (Z i) (t i) (c i) (b i) (T i)
      (P i) (L i) (B i) (U i) (V i) (rows i) := by
  have en := PolyEnum.fin hn
  exact periodSketchAccept_poly en hr hu hs hT hP hL hB
    (scaleWrittenMatrix_poly en hr (hb.rat_div (Poly.const (2^5 : ℚ))) hU)
    (scaleWrittenMatrix_poly en hu (sketchBound_poly hs.toPoly hb) hV) hRows

variable {p a n r u d : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(a+1)} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod (p^(a+1)))}
    {T : Fin n → Fin n → Fin n → ℚ}
    {α : Type} {ι : α → Type} [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (ι a)]

set_option maxHeartbeats 1200000 in
/-- Given the encoded comparison metrics and a valid descent calculus,
the computed trial passes the exact tests with probability at least one
half using its own numerical budgets. -/
theorem primePowerComputedSketch_reject_half
    (hz : IsPrimitiveRoot ζ (p^(a+1))) (odd : 2 < p)
    (pres : IsPrimePowerPeriodPresentation ζ F θ A) (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (missing : PrimePowerMissingFibers A)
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
    let m := p^(a+1)
    let s := sketchBatchSize n (3*C.nZ) C.t C.cStar
    let trial := primePowerComputedSketchTrial m C.nZ C.t C.cStar b (writeCells A) T B U
    (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob {bits |
      ¬ primePowerComputedSketchAccept C.nZ C.t C.cStar b T P L B U V (trial.2 bits)} ≤ 1/2 := by
  let m := p^(a+1)
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let s := sketchBatchSize n (3*C.nZ) C.t C.cStar
  let ρ := sketchBound s b
  let loss := sketchRoundLoss s C.t C.cStar b
  let H := √((s : ℝ)*(b : ℝ)) / 2^(C.t+2)
  let ε := (128*((C.cStar : ℝ)+1))⁻¹
  let caps := primePowerMetricCaps m b T U
  let cap := (b/2^5 : ℚ) • U
  let liftCap := ρ • V
  have pos (v : Place F) : ((U.map θ.equivFun.symm).map v).PosDef := by rw [metric]; exact C.L.totPos v
  obtain ⟨g0, m0, diag, coord⟩ := primePowerMetricCaps_spec hz pres hT hOne U pos b hb.le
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
  let q := sketchBudgetExponent m n r caps.1 caps.2 loss
  let trial := primePowerPrecisionTrial m q (2^q) s (writeCells A) T B
  have result : (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob
      {bits | ¬ periodSketchAccept T P L B cap liftCap (trial.2 bits)} ≤ 1/2 :=
    primePowerSketch_reject_half (s := s) hz odd pres hT hOne missing v₀ C valid P L B cap liftCap
      hs b ρ caps.1 caps.2 loss g0 m0 ld hH hb hε e4 project lift projectCap liftCap_eq psd upper
      diag' coord' capOK tolOK row batch
  have trialEq : primePowerComputedSketchTrial m C.nZ C.t C.cStar b (writeCells A) T B U = trial := by
    rfl
  have acceptEq (rows : Fin s → Fin r → Fin n → ℚ) :
      primePowerComputedSketchAccept C.nZ C.t C.cStar b T P L B U V rows =
        periodSketchAccept T P L B cap liftCap rows := by
    rfl
  dsimp only
  rw [trialEq]
  simpa only [acceptEq] using result

end PrimeFiltration
