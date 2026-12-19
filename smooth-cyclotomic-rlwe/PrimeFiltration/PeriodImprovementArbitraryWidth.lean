import PrimeFiltration.PeriodImprovementVanish
import QL.P01.Descent.Count

namespace PrimeFiltration.OneField

open QL QL.Descent Matrix NumberField Module
open scoped MatrixOrder

variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι]

/-- Change only the variance along the exceptional direction of the
improvement Gaussian. -/
noncomputable def periodStretchMetric {P : Matrix ι ι E} {χ : ι → E}
    (pos : TotPos P) (nz : χ ≠ 0) {w : Place E → ℝ} (wpos : ∀ v, 0 < w v) : Metric E ι :=
  .ofReal (fun v => stretch (P.map v) (atPlace v χ) ((w v)^2))
    (fun v => stretch_posDef (pos v) (mt (atPlace_eq_zero v).1 nz) (pow_pos (wpos v) 2))

set_option maxHeartbeats 2000000 in
/-- Under the widened covariance trace bound and a uniform scalar
clearing the trace-dual enlargement, the auxiliary mass is bounded. -/
theorem periodStretchMass_le_of_scale [IsTotallyReal E]
    {M : HermitianLattice E ι} [M.Full] {P q : Matrix ι ι E} {χ : ι → E}
    {scale : ℝ} (sp : 0 < scale) {p : ℕ} (hp : 0 < p)
    (clears : ∀ x ∈ sharpMod M.carrierModule, (p : E) • x ∈ M.carrierModule)
    (scale_ge : (p : ℝ)^2 ≤ scale)
    (pos : TotPos P) (nz : χ ≠ 0) {c d : ℚ} (hc : 0 ≤ c) (hd : 0 < d)
    (Kpos : TotPos (q+(c : E) • sqf χ))
    {H : Metric E ι} (hH : H.Over (q+(d : E) • sqf χ))
    (noLine : ∀ X : M.Saturated, moduleRank X.1 = 1 → H.degree X.1 ≤ 0)
    (trace : ∑ v : Place E, (((P.map v)⁻¹ * (q+(c : E) • sqf χ).map v).trace) ≤
      1/(128*scale))
    {w : Place E → ℝ} (wpos : ∀ v, 0 < w v)
    (ww : ∀ v : Place E, axisVal (P.map v) (atPlace v χ) +
      (256 * scale * finrank ℚ E)*(d : ℝ)/2 ≤ (w v)^2) :
    (periodStretchMetric pos nz wpos).mass (sharpMod M.carrierModule) ≤ 3/2 := by
  let Y := periodStretchMetric pos nz wpos
  let N := finrank ℚ E
  let e : ℝ := scale
  let H₀ := H.smul (fun _ => e) (fun _ => by dsimp [e]; positivity)
  let Q := q + (c : E) • sqf χ
  let σ : ℝ := 256 * scale * N
  have ppos := hp
  have npos : 0 < N := finrank_pos
  have epos : 0 < e := sp
  have dpos : (0 : ℝ) < d := Rat.cast_pos.2 hd
  have σpos : 0 < σ := by dsimp [σ]; positivity
  have hAxis (v : Place E) : (atPlace v χ) ≠ 0 := mt (atPlace_eq_zero v).1 nz
  have each (v : Place E) :
      ((Y.gram v)⁻¹ * H.gram v).trace ≤ ((P.map v)⁻¹ * Q.map v).trace + 2/σ := by
    have av := axisVal_pos (pos v) (hAxis v)
    have var : σ*(d : ℝ)/2 ≤ (w v)^2 := (le_add_of_nonneg_left av.le).trans (ww v)
    have up : P.map v ≤ stretch (P.map v) (atPlace v χ) ((w v)^2) :=
      le_stretch ((le_add_of_nonneg_right (by positivity : 0 ≤ σ*(d : ℝ)/2)).trans (ww v))
    have hle : H.gram v ≤ Q.map v + (d : ℝ) • sqf (atPlace v χ) := by
      dsimp only [Q]
      rw [hH v, Matrix.map_add _ (map_add v), QL.map_ratCast_smul, map_sqf,
        Matrix.map_add _ (map_add v), QL.map_ratCast_smul, map_sqf]
      have posC : 0 ≤ (c : ℝ) • sqf (atPlace v χ) :=
        smul_nonneg (Rat.cast_nonneg.2 hc) (posSemidef_sqf (atPlace v χ)).nonneg
      exact add_le_add_left (le_add_of_nonneg_right posC) _
    change ((stretch (P.map v) (atPlace v χ) ((w v)^2))⁻¹ * H.gram v).trace ≤ _
    refine (trace_stretch_inv_mul_le (pos v) (hAxis v) (pow_pos (wpos v) 2) up (Kpos v).posSemidef hle).trans ?_
    apply add_le_add_right
    calc
      _ ≤ (d : ℝ)/(σ*(d : ℝ)/2) := div_le_div_of_nonneg_left dpos.le (by positivity) var
      _ = _ := by field_simp
  have traceH : ∑ v : Place E, ((Y.gram v)⁻¹ * H₀.gram v).trace ≤ 1/2^6 := by
    have g (v : Place E) : ((Y.gram v)⁻¹ * H₀.gram v).trace = e*((Y.gram v)⁻¹ * H.gram v).trace := by
      change ((Y.gram v)⁻¹ * (e • H.gram v)).trace = _
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
    simp only [g, ← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => each v) epos.le).trans
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_place, nsmul_eq_mul]
    calc
      _ ≤ e*(1/(128*scale) + (N : ℝ)*(2/σ)) := mul_le_mul_of_nonneg_left
        (add_le_add_left trace _) epos.le
      _ = _ := by
        dsimp only [e, σ]
        have hN : (N : ℝ) ≠ 0 := (Nat.cast_pos.2 npos).ne'
        have scale_ne := sp.ne'
        field_simp
        ring
  have short (x : ι → E) (hx : x ∈ M.carrierModule) (hn : x ≠ 0) : 1 ≤ H.inner x x := by
    have xp : 0 < H.inner x x := mean_pos fun v => H.squaredNormAt_pos v hn
    have b := (M.withMetric H).neg_log_norm_le_deg_line hx hn
    change -Real.log √(H.inner x x) ≤ H.degree (M.line x).1 at b
    have e := noLine (M.line x) (M.rk_line (Submodule.subset_span hx) hn)
    calc
      (1 : ℝ) ≤ Real.exp (-2*H.degree (M.line x).1) := Real.one_le_exp (by linarith)
      _ ≤ H.inner x x := (Real.le_log_iff_exp_le xp).1 (by linarith [Real.log_sqrt xp.le])
  have len (x : ι → E) (hx : x ∈ sharpMod M.carrierModule) (hn : x ≠ 0) :
      1 ≤ 4*H₀.inner x x := by
    have nonzero : (p : E) • x ≠ 0 := smul_ne_zero (Nat.cast_ne_zero.2 ppos.ne') hn
    have low := short _ (clears x hx) nonzero
    have lower : H.inner ((p : E) • x) ((p : E) • x) ≤ H₀.inner x x := by
      rw [Metric.inner_self, Metric.inner_self]
      apply mean_le_mean
      intro v
      simp only [Metric.squaredNormAt, map_smulₛₗ, Metric.squaredNormOver_smul]
      change _ ≤ (H.smul _ _).squaredNormOver v (atPlace v x)
      rw [Metric.squaredNormOver_smul_metric, map_natCast]
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg p)]
      exact mul_le_mul_of_nonneg_right scale_ge (H.squaredNormAt_pos v hn).le
    linarith [low.trans lower]
  have bound := mass_sharpMod_sub_one_le (S := Y) len traceH
  linarith

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]

omit [Fintype ι] [DecidableEq ι] [IsTotallyReal F] in
theorem periodSmul_mem_of_mem_sharpMod (hz : IsPrimitiveRoot ζ p)
    {X : Submodule (𝓞 F) (ι → F)} {x : ι → F} (h : x ∈ sharpMod X) : (p : F) • x ∈ X := by
  refine sharpMod_induction (p := fun x => (p : F) • x ∈ X) (fun a ha y hy => ?_)
    (by simp) (fun x y hx hy => by rw [smul_add]; exact add_mem hx hy) h
  rw [smul_smul]
  let b : 𝓞 F := ⟨(p : F)*a, periodSharpIntegral hz ha⟩
  exact X.smul_mem b hy

set_option maxHeartbeats 2000000 in
/-- The stretched Gaussian's dual mass stays bounded whenever the
corrected metric has no positive saturated line and the exceptional
variance satisfies the prescribed lower bound. -/
theorem periodStretchMass_le (hz : IsPrimitiveRoot ζ p)
    {M : HermitianLattice F ι} [M.Full] {P q : Matrix ι ι F} {χ : ι → F}
    (pos : TotPos P) (nz : χ ≠ 0) {c d : ℚ} (hc : 0 ≤ c) (hd : 0 < d)
    (Kpos : TotPos (q+(c : F) • sqf χ))
    {H : Metric F ι} (hH : H.Over (q+(d : F) • sqf χ))
    (noLine : ∀ X : M.Saturated, moduleRank X.1 = 1 → H.degree X.1 ≤ 0)
    (trace : ∑ v : Place F, (((P.map v)⁻¹ * (q+(c : F) • sqf χ).map v).trace) ≤
      1/(128*(p : ℝ)^2))
    {w : Place F → ℝ} (wpos : ∀ v, 0 < w v)
    (ww : ∀ v : Place F, axisVal (P.map v) (atPlace v χ) +
      (periodShearVariance p (finrank ℚ F) : ℝ)*(d : ℝ)/2 ≤ (w v)^2) :
    (periodStretchMetric pos nz wpos).mass (sharpMod M.carrierModule) ≤ 3/2 := by
  exact periodStretchMass_le_of_scale (by positivity : 0 < (p : ℝ)^2)
    (Fact.out : p.Prime).pos (fun _ hx => periodSmul_mem_of_mem_sharpMod hz hx) le_rfl
    pos nz hc hd Kpos hH noLine trace wpos (fun v => by
      simpa [periodShearVariance, Nat.cast_mul, Nat.cast_pow] using ww v)

end PrimeFiltration.OneField
