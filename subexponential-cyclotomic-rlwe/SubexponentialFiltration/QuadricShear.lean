import SubexponentialFiltration.IndependentQuadric
import PrimeFiltration.PrimePowerQuadricShear
import PrimeFiltration.PeriodImprovementPositiveLine

namespace SubexponentialFiltration

open QL QL.P01 QL.Descent Matrix Module NumberField PrimeFiltration OneField
open scoped MatrixOrder

variable {E J U V α : Type} {τ : α → Type} [Field E] [NumberField E]
  [IsTotallyReal E] [Fintype J] [Fintype U] [Fintype V] [Fintype α] [LinearOrder α] [OrderBot α]
  [DecidableEq J] [DecidableEq U] [∀ a, Fintype (τ a)]
  {C : Calculus E J U V α τ} {q G : Matrix J J E} {χ : J → E}

omit [IsTotallyReal E] [Fintype J] [DecidableEq J] in
/-- The correction coefficient of a split-scale quadric. -/
theorem independentQuadric_correction (lam I : ℚ) :
    (lam : E) • sqf (periodQuadricPsi I χ) = ((lam/I^2 : ℚ) : E) • sqf χ := by
  ext i j
  simp only [periodQuadricPsi, Matrix.smul_apply, sqf, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Rat.cast_div, Rat.cast_pow, Rat.cast_one]
  ring

/-- The intrinsic quadric trace and flag bounds give the written
sampler's trace and small-variance inputs with independent parameters. -/
theorem independentQuadric_shearConditions (valid : C.Valid)
    {Θ lam I : ℚ} (quadric : PeriodQuadricResult C Θ lam I χ q G)
    (Ipos : 0 < I) {d : ℕ} (hd : 0 < d) {R : ℚ}
    (width : ((128*d*finrank ℚ E : ℕ) : ℝ) * ((Θ*lam : ℚ) : ℝ) / ((3/4 : ℝ) * I)^2 +
      (primePowerShearVariance d (finrank ℚ E) : ℝ)*((lam/I^2 : ℚ) : ℝ)/2 ≤
        1/(finrank ℚ E*(R : ℝ)^2)) :
    let c := lam/I^2
    let K := q + (c : E) • sqf χ
    let P := primePowerShearBase d G
    TotPos G ∧ χ ≠ 0 ∧ TotPos K ∧
    C.L.TraceCond (fun v => K.map v) G (Θ*lam) ∧
    (∑ v : Place E, (((P.map v)⁻¹ * K.map v).trace) ≤ 1/(128*(d : ℝ))) ∧
    (∀ v : Place E, axisVal (P.map v) (atPlace v χ) +
      (primePowerShearVariance d (finrank ℚ E) : ℝ)*(c : ℝ)/2 ≤
        1/(finrank ℚ E*(R : ℝ)^2)) := by
  intro c K P
  obtain ⟨nz, bound⟩ := primePowerShearAxis_bound valid hd Ipos quadric
  have corr := independentQuadric_correction (χ := χ) lam I
  have pos := quadric.positive
  have trace := quadric.trace
  rw [corr] at pos trace
  refine ⟨trace.pos,nz,pos,trace,?_,fun v => (add_le_add_left (bound v) _).trans width⟩
  have t := trace.sum_trace_le (c := 128*d) (by positivity)
  simpa only [P, primePowerShearBase, Nat.cast_mul, Nat.cast_ofNat] using t

/-- Under a bound on all underlying line degrees, a sufficiently large
independent vanishing-form scale excludes positive-degree lines in the
prepared quadric. -/
theorem independentQuadric_noLine (valid : C.Valid)
    {Θ lam I : ℚ} (quadric : PeriodQuadricResult C Θ lam I χ q G)
    (Ipos : 0 < I) (lamPos : 0 < lam) (hg : C.g = 1) {x : ℝ}
    (promise : ∀ W : C.U.Saturated, moduleRank W.1 = 1 → C.U.metric.degree W.1 ≤ x)
    (level : (2*C.j : ℕ) * x ≤ Real.log ((lam : ℝ)/2)/2) :
    let c := lam/I^2
    let corr := independentQuadric_correction (χ := χ) lam I
    let pos : TotPos (q + (c : E) • sqf χ) := corr ▸ quadric.positive
    ∀ W : C.L.Saturated, moduleRank W.1 = 1 →
      (Metric.ofE _ pos).degree W.1 ≤ 0 := by
  intro c corr pos W rk
  let H := Metric.ofE (q+(c : E) • sqf χ) pos
  have nonempty : W.1 ≠ ⊥ := by
    intro h
    rw [h, moduleRank_bot] at rk
    omega
  obtain ⟨y, hy, ynz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonempty
  have : C.L.toHermitianLattice.Full := C.L.full
  have hle : C.L.line y ≤ W := by
    have hspan : Submodule.span E {y} ≤ W.span :=
      Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span hy))
    calc
      C.L.line y ≤ C.L.saturatedCut W.span := by
        intro z hz
        exact ⟨hz.1, hspan hz.2⟩
      _ = W := W.saturatedCut_span
  have eq : C.L.line y = W := HermitianLattice.Saturated.eq_of_le_of_rk_le hle
    (by rw [rk, C.L.rk_line (C.L.mem_span y) ynz])
  by_contra! positive
  have hdeg : 0 < H.degree (C.L.line y).1 := by rwa [eq]
  have hc : 0 < c := div_pos lamPos (sq_pos_of_pos Ipos)
  obtain ⟨pure, large⟩ := periodImprovementPositiveLine_spec valid quadric Ipos hc le_rfl corr
    (Metric.over_ofE _ pos) ynz hdeg
  have flag := valid.flag_of_pure y ynz pure
  obtain ⟨rank, degree⟩ := valid.sub_spec y ynz flag
  have cEq : (c : ℝ) * (I : ℝ)^2 / 2 = (lam : ℝ)/2 := by
    dsimp [c]
    push_cast
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (Rat.cast_pos.2 Ipos).ne')]
  rw [cEq, degree] at large
  rw [hg] at rank
  have hbound := mul_le_mul_of_nonneg_left (promise _ rank) (Nat.cast_nonneg (α := ℝ) (2*C.j))
  exact (large.trans_le (hbound.trans level)).false

end SubexponentialFiltration
