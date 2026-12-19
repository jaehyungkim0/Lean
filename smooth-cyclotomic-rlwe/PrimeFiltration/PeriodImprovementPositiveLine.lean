import PrimeFiltration.PeriodImprovementLineGeometry
import PrimeFiltration.PeriodImprovementBounds

namespace PrimeFiltration.OneField

open QL QL.Descent Matrix NumberField Module
open scoped MatrixOrder

variable {E J U V α : Type} {τ : α → Type} [Field E] [NumberField E]
    [Fintype J] [Fintype U] [Fintype V] [Fintype α] [LinearOrder α] [OrderBot α]
    [DecidableEq J] [DecidableEq U] [∀ a, Fintype (τ a)] [IsTotallyReal E]
    {C : Calculus E J U V α τ} {q G : Matrix J J E} {χ : J → E}

omit [IsTotallyReal E] in
theorem periodCorrectedForm_mono {c d : ℚ} (h : c ≤ d) :
    TotLe (q + (c : E) • sqf χ) (q + (d : E) • sqf χ) := by
  intro v
  rw [Matrix.map_add _ (map_add v), Matrix.map_add _ (map_add v), QL.map_ratCast_smul,
    QL.map_ratCast_smul, map_sqf]
  have le : (c : ℝ) ≤ d := Rat.cast_le.2 h
  exact add_le_add_right (smul_le_smul_of_nonneg_right le (posSemidef_sqf (atPlace v χ)).nonneg) _

set_option maxHeartbeats 1800000 in
/-- Increasing the correction of an intrinsic quadric preserves the
pure-line conclusion. A positive line for the larger correction has
the stated lower bound on its original degree. -/
theorem periodImprovementPositiveLine_spec (valid : C.Valid)
    {Θ lam I : ℚ} (quadric : PeriodQuadricResult C Θ lam I χ q G) (Ipos : 0 < I)
    {c d : ℚ} (hd : 0 < d) (hcd : c ≤ d)
    (corr : (lam : E) • sqf (periodQuadricPsi I χ) = (c : E) • sqf χ)
    {H : Metric E J} (hH : H.Over (q + (d : E) • sqf χ))
    {y : J → E} (nz : y ≠ 0) (hdeg : 0 < H.degree (C.L.line y).1) :
    C.Pure y ∧ Real.log ((d : ℝ)*(I : ℝ)^2/2)/2 < C.L.metric.degree (C.L.line y).1 := by
  let K := q + (lam : E) • sqf (periodQuadricPsi I χ)
  let X := (C.L.line y).1
  let a : ℝ := (d : ℝ)*(I : ℝ)^2/2
  have apos : 0 < a := by have dpos : (0 : ℝ) < d := Rat.cast_pos.2 hd
                          have iPos : (0 : ℝ) < I := Rat.cast_pos.2 Ipos
                          dsimp [a]; positivity
  have fg : X.FG := C.L.fg_of_le (C.L.line y).2.le
  have rk : moduleRank X = 1 := C.L.rk_line (C.L.mem_span y) nz
  have H1 : TotLe K (q + (d : E) • sqf χ) := by
    change TotLe (q + _) _
    rw [corr]
    exact periodCorrectedForm_mono hcd
  have dom (v : Place E) (z : J → E) :
      (Metric.ofE K quadric.positive).squaredNormAt v z ≤ H.squaredNormAt v z := by
    rw [(Metric.over_ofE K quadric.positive).squaredNormAt_eq, hH.squaredNormAt_eq, map_form, map_form]
    exact quad_mono (H1 v) _
  have pure : C.Pure y := quadric.lines y nz (hdeg.trans_le (Metric.deg_anti _ fg fun v z _ => dom v z))
  have flag := valid.flag_of_pure y nz pure
  have sq (v : Place E) : a * C.L.metric.squaredNormAt v y ≤ H.squaredNormAt v y := by
    obtain ⟨b, _, hb⟩ := valid.exists_smul_mem nz flag v
    have unit : b*(b*C.L.metric.squaredNormAt v y) = 1 := by
      simpa only [quad_apply, ← C.L.over v, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Metric.squaredNormAt_real] using
        (hermitianProduct_ofReal _ (b • atPlace v y)).symm.trans (C.L.unit v _ hb)
    have le_sq : (3/4*(I : ℝ))^2 ≤ (b * v (χ ⬝ᵥ y))^2 := by
      have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3/4*(I : ℝ))
        (quadric.le_abs v (b • atPlace v y) hb) 2
      rwa [sq_abs, dotProduct_smul, ← map_dotProduct, smul_eq_mul] at h
    have leTwo : (I : ℝ)^2 * C.L.metric.squaredNormAt v y ≤ 2*(v (χ ⬝ᵥ y))^2 := by
      calc
        _ = (16/9 : ℝ)*((3/4*(I : ℝ))^2*C.L.metric.squaredNormAt v y) := by ring
        _ ≤ 2*((b*v (χ ⬝ᵥ y))^2*C.L.metric.squaredNormAt v y) := by
          have := C.L.metric.squaredNormAt_nonneg v y
          gcongr
          norm_num
        _ = _ := by linear_combination 2*(v (χ ⬝ᵥ y))^2*unit
    rw [hH.squaredNormAt_eq, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, bil_sqf,
      quadric.vanishes y flag, zero_add, smul_eq_mul, map_mul, map_ratCast, ← pow_two, map_pow]
    dsimp only [a]
    have dpos : (0 : ℝ) ≤ d := Rat.cast_nonneg.2 hd.le
    nlinarith only [mul_le_mul_of_nonneg_left leTwo dpos]
  have scaled : H.degree X ≤ C.L.metric.degree X - Real.log a / 2 := by
    calc
      _ ≤ (C.L.metric.smul (fun _ => a) fun _ => apos).degree X := by
        apply Metric.deg_anti _ fg
        intro v z hz
        have zmem : z ∈ Submodule.span E {y} := hz.2
        obtain ⟨e,rfl⟩ := Submodule.mem_span_singleton.1 zmem
        simp only [Metric.squaredNormAt, map_smulₛₗ, Metric.squaredNormOver_smul,
          Metric.squaredNormOver_smul_metric]
        gcongr _ * ?_
        exact sq v
      _ = _ := by rw [Metric.deg_smul _ fg, rk, mean_const, Nat.cast_one, one_mul]
  exact ⟨pure, by linarith [hdeg.trans_le scaled]⟩

end PrimeFiltration.OneField
