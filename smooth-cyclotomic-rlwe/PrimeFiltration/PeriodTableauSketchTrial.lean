import PrimeFiltration.PeriodTableauSketchNets

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix Module NumberField ProbabilityTheory
open scoped MatrixOrder

variable {p n r u d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    {I J α : Type} {κ : α → Type}
    [Fintype I] [Fintype J] [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (κ a)]

set_option maxHeartbeats 1400000 in
/-- The computed trial succeeds with probability at least one half when its
matrix encodings describe a valid intrinsic calculus in tableau coordinates. -/
theorem computedTableauSketch_reject_half [DecidableEq I] [DecidableEq J]
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : Place F) (C : Calculus F I J (Fin d) α κ) (valid : C.Valid)
    (e : Fin r ≃ I) (f : Fin u ≃ J)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (V : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (b : ℚ) (hb : 0 < b) (X : Matrix I I F) (symmetric : X.IsSymm)
    (project : ((P.map θ.equivFun.symm)ᵀ) = C.projMat.submatrix (Prod.map e e) (Prod.map e e))
    (lift : ∀ x : Fin r → F, Matrix.ofPairs (L.map θ.equivFun.symm *ᵥ x) =
      (C.lift₀ (x ∘ e.symm)).submatrix f f)
    (matrix : B.map θ.equivFun.symm = X.submatrix e e)
    (metric : U.map θ.equivFun.symm = C.L.T.submatrix e e)
    (liftMetric : V.map θ.equivFun.symm = C.L'.T.submatrix f f)
    (psd : ∀ v : Place F, (X.map v).PosSemidef)
    (upper : ∀ v : Place F, X.map v ≤ (b : ℝ) • C.L.T.map v) :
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
  have pos (v : Place F) : ((U.map θ.equivFun.symm).map v).PosDef := by
    rw [metric]
    exact (C.L.totPos v).submatrix e.injective
  obtain ⟨g0, m0, diag, coord⟩ := periodMetricCaps_spec hz pres size realField U pos b hb.le
  have br : (0 : ℝ) < b := Rat.cast_pos.2 hb
  obtain ⟨hs, hH, hε, e4, row, batch⟩ := sketchBatchSize_spec n (3*C.nZ) C.t C.cStar br
  obtain ⟨ld, _, capOK, tolOK⟩ := sketchRoundLoss_spec C.t C.cStar hs hb
  have hLoss : (0 : ℝ) ≤ loss := by exact_mod_cast ld.le
  have projectCap : cap.map θ.equivFun.symm = (((b/2^5 : ℚ) : F) • C.L.T).submatrix e e := by
    apply Matrix.ext
    intro i j
    simp only [cap, Matrix.map_apply, Matrix.smul_apply, Matrix.submatrix_apply, map_smul]
    rw [Rat.cast_smul_eq_qsmul F]
    exact congrArg ((b / 2^5 : ℚ) • ·) (congrFun₂ metric i j)
  have liftCap_eq : liftCap.map θ.equivFun.symm = ((ρ : F) • C.L'.T).submatrix f f := by
    apply Matrix.ext
    intro i j
    simp only [liftCap, Matrix.map_apply, Matrix.smul_apply, Matrix.submatrix_apply, map_smul]
    rw [Rat.cast_smul_eq_qsmul F]
    exact congrArg (ρ • ·) (congrFun₂ liftMetric i j)
  let Uv (v : Place F) := (C.L.T.map v).submatrix e e
  have metricV (v : Place F) : (U.map θ.equivFun.symm).map v = Uv v := by rw [metric]; rfl
  have matrixV (v : Place F) : (B.map θ.equivFun.symm).map v = (X.map v).submatrix e e := by
    rw [matrix]
    rfl
  have psd' (v : Place F) : ((B.map θ.equivFun.symm).map v).PosSemidef := by
    rw [matrixV]
    exact (psd v).submatrix e
  have upper' (v : Place F) : (B.map θ.equivFun.symm).map v ≤ (b : ℝ) • Uv v := by
    rw [matrixV]
    exact Matrix.submatrix_mono (upper v) e
  have diag' (v : Place F) (j : Fin r) : (b : ℝ) * Uv v j j ≤ (caps.1 : ℝ) := by
    rw [← metricV]
    exact diag v j
  let q := sketchBudgetExponent p n r caps.1 caps.2 loss
  have eval (v : Place F) (z : Fin r → ℂ) (hz' : hermitianProduct (Uv v) z = 1) :=
    sketchBudgetExponent_correct p n r caps.1 caps.2 loss g0 m0 ld
      (Finset.sum_nonneg (fun j _ => norm_nonneg (z j))) (coord v z (by rwa [metricV]))
  obtain ⟨Z, pairs, card, pairCard, unit, pairUnit, included, implies⟩ :=
    periodTableauSketchNets (s := s) C valid e X symmetric b ρ
      (add_nonneg hH hLoss) (by positivity) capOK tolOK
  obtain ⟨places, tail, _⟩ := precisionPeriodTrial_failure hz pres size realField v₀ B psd' q (2^q)
    (by positivity) hs Uv (by exact_mod_cast g0) hH hLoss br hε e4 upper' diag'
    Z pairs (3*C.nZ) card pairCard unit pairUnit included (fun v z hz' => eval v z (unit v z hz'))
  let trial := precisionPeriodTrial p q (2^q) s (writeCells A) B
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
  simp only [acceptEq]
  refine le_trans ?_ (tail.trans ?_)
  · apply PMF.pr_mono
    intro bits reject event
    apply reject
    let z (l : Fin s) (j : Fin r) := θ.equivFun.symm (trial.2 bits l j)
    have event' : SketchEvent (fun v : Place F => (X.map v).submatrix e e) Z pairs ((H + loss)^2)
        (√2 * ε * b + loss * (2*H + loss)) (fun v l => atPlace v (z l)) := by
      have row_eq (v : Place F) (l : Fin s) : atPlace v (z l) =
          readFun θ v ((precisionPeriodTrial p q (2^q) s (writeCells A) B).2 bits l) := rfl
      refine ⟨?_, ?_⟩
      · intro v l x hx
        have atW := event.1 (places.symm v) l x
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, row_eq] using
          atW (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hx)
      · intro v x hx
        have atW := event.2 (places.symm v) x
        simpa only [Function.comp_apply, Equiv.apply_symm_apply, row_eq, matrixV] using
          atW (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hx)
    have passes := periodSketchAccept_transported hz pres size realField C e f P L B cap liftCap (trial.2 bits)
      project lift X _ _ matrix projectCap liftCap_eq
    dsimp only at passes
    exact passes.2 (implies z event')
  · simpa only [Fintype.card_fin] using sketchTail_half (n := n) (s := s) (M := 3*C.nZ) br row batch

end PrimeFiltration.OneField
