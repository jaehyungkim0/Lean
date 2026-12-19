import PrimeFiltration.TableMetricCaps
import PrimeFiltration.SmoothTotientSketchAcceptance
import PrimeFiltration.PrimePowerSketchFromMetric
import PrimeFiltration.PeriodSketchSlack

namespace PrimeFiltration
open QL QL.Descent Module NumberField Matrix ProbabilityTheory OneField
open scoped MatrixOrder

/-- A written sketch trial with its count, cutoff, mesh and precision
computed from the written comparison metric and calculus parameters. -/
noncomputable def smoothComputedSketchTrial {n r N : ℕ} (m Z t c : ℕ) [NeZero m] (b : ℚ) (D : Matrix (Fin N) (Fin n) ℚ)
    (T : Fin n → Fin n → Fin n → ℚ)
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Σ L : ℕ, (Fin (sketchBatchSize n (3*Z) t c) → Fin L → Bool) →
      Fin (sketchBatchSize n (3*Z) t c) → Fin r → Fin n → ℚ :=
  let (G,M) := tableMetricCaps m b T (tableLatticeIdentity T) U
  let q := smoothSketchExponent m n r G M (sketchRoundLoss (sketchBatchSize n (3*Z) t c) t c b)
  smoothPrecisionTrial m q (2^q) (sketchBatchSize n (3*Z) t c) D T B

theorem smoothComputedSketchTrial_poly {Γ : Ctx} {m n r N Z t c : Γ.ι → ℕ} [∀ i, NeZero (m i)] {b : Γ.ι → ℚ}
    {D : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B U : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {bits : ∀ i, Fin (sketchBatchSize (n i) (3*Z i) (t i) (c i)) →
        Fin (smoothFactors (T i) (B i)).length → Bool}
    (hm : PolyU Γ m) (hN : PolyU Γ N) (hn : PolyU Γ n) (hr : PolyU Γ r) (ht : PolyU Γ t) (hc : Poly Γ c)
    (hs : PolyU Γ fun i => sketchBatchSize (n i) (3*Z i) (t i) (c i))
    (hb : Poly Γ b) (hD : Poly Γ D) (hT : Poly Γ T) (hB : Poly Γ B) (hU : Poly Γ U) (hbits : Poly Γ bits) :
    Poly Γ fun i => (smoothComputedSketchTrial (m i) (Z i) (t i) (c i) (b i) (D i) (T i) (B i) (U i)).2 (bits i) := by
  have caps := tableMetricCaps_poly hm.toPoly hb hn hr hT (tableLatticeIdentity_poly hn hr hT) hU
  have loss := sketchRoundLoss_poly hs.toPoly ht hc hb
  have q := smoothSketchExponent_poly hm.toPoly hn hr.toPoly caps.fst caps.snd loss
  exact smoothPrecisionTrial_poly hm hN hn hr q ((QL.Poly.const (2 : ℕ)).nat_pow q) hs hD hT hB hbits

variable {m n r u d : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {basis : Basis (Fin n) ℤ (𝓞 F)} {T : Fin n → Fin n → Fin n → ℚ}
    {α : Type} {ι : α → Type} [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (ι a)]

local notation "θ" => basis.localizationLocalization ℚ (nonZeroDivisors ℤ) F

set_option maxHeartbeats 1200000 in
/-- Given the encoded comparison metrics and a valid descent calculus,
the computed trial passes the exact tests with probability at least one
half using its own numerical budgets. -/
theorem smoothComputedSketch_reject_half
    (root : IsPrimitiveRoot ζ m)
    (D : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ j, D.col j = (root.powerBasis ℚ).basis.equivFun ((basis j : F) : K))
    (short : ∀ (w : Place F) j, |w (basis j : F)| ≤ m)
    (hT : IsMultiplicationTable θ T)
    (v₀ : Place F) (C : Calculus F (Fin r) (Fin u) (Fin d) α ι) (valid : C.Valid)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (V : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (b : ℚ) (hb : 0 < b)
    (project : (P.map (θ).equivFun.symm)ᵀ = C.projMat)
    (lift : ∀ x : Fin r → F, Matrix.ofPairs (L.map (θ).equivFun.symm *ᵥ x) = C.lift₀ x)
    (metric : U.map (θ).equivFun.symm = C.L.T) (liftMetric : V.map (θ).equivFun.symm = C.L'.T)
    (psd : ∀ v : Place F, ((B.map (θ).equivFun.symm).map v).PosSemidef)
    (upper : ∀ v : Place F, ((B.map (θ).equivFun.symm).map v) ≤ (b : ℝ) • C.L.T.map v) :
    let s := sketchBatchSize n (3*C.nZ) C.t C.cStar
    let trial := smoothComputedSketchTrial m C.nZ C.t C.cStar b D T B U
    (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob {bits |
      ¬ primePowerComputedSketchAccept C.nZ C.t C.cStar b T P L B U V (trial.2 bits)} ≤ 1/2 := by
  let s := sketchBatchSize n (3*C.nZ) C.t C.cStar
  let ρ := sketchBound s b
  let loss := sketchRoundLoss s C.t C.cStar b
  let H := √((s : ℝ)*(b : ℝ)) / 2^(C.t+2)
  let ε := (128*((C.cStar : ℝ)+1))⁻¹
  let caps := tableMetricCaps m b T (tableLatticeIdentity T) U
  let cap := (b/2^5 : ℚ) • U
  let liftCap := ρ • V
  have pos (v : Place F) : ((U.map (θ).equivFun.symm).map v).PosDef := by rw [metric]; exact C.L.totPos v
  obtain ⟨g0, m0, diag, coord⟩ := tableMetricCaps_spec (p := m) (by simpa only [Basis.localizationLocalization_apply] using short) hT _ U (tableLatticeIdentity_correct hT) pos b hb.le
  have br : (0 : ℝ) < b := Rat.cast_pos.2 hb
  obtain ⟨hs, hH, hε, e4, row, batch⟩ := sketchBatchSize_spec n (3*C.nZ) C.t C.cStar br
  obtain ⟨ld, _, capOK, tolOK⟩ := sketchRoundLoss_spec C.t C.cStar hs hb
  have projectCap : cap.map (θ).equivFun.symm = ((b/2^5 : ℚ) : F) • C.L.T := by
    rw [← metric]
    apply Matrix.ext
    intro i j
    simp only [cap, Matrix.map_apply, Matrix.smul_apply]
    rw [map_smul]
    exact (Rat.cast_smul_eq_qsmul F _ _).symm
  have liftCap_eq : liftCap.map (θ).equivFun.symm = (ρ : F) • C.L'.T := by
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
  let q := smoothSketchExponent m n r caps.1 caps.2 loss
  let trial := smoothPrecisionTrial m q (2^q) s D T B
  have result : (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob
      {bits | ¬ periodSketchAccept T P L B cap liftCap (trial.2 bits)} ≤ 1/2 :=
    smoothSketch_reject_half (s := s) root D cols short hT v₀ C valid P L B cap liftCap
      hs b ρ caps.1 caps.2 loss g0 m0 ld hH hb hε e4 project lift projectCap liftCap_eq psd upper
      diag' coord' capOK tolOK row batch
  have trialEq : smoothComputedSketchTrial m C.nZ C.t C.cStar b D T B U = trial := by
    rfl
  have acceptEq (rows : Fin s → Fin r → Fin n → ℚ) :
      primePowerComputedSketchAccept C.nZ C.t C.cStar b T P L B U V rows =
        periodSketchAccept T P L B cap liftCap rows := by
    rfl
  dsimp only
  rw [trialEq]
  simpa only [acceptEq] using result

end PrimeFiltration
