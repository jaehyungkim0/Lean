import PrimeFiltration.PrimePowerCodifferent
import PrimeFiltration.PeriodImprovementArbitraryWidth
import PrimeFiltration.PeriodImprovementShear

namespace PrimeFiltration

open QL QL.Descent OneField Matrix NumberField Module
open scoped MatrixOrder

variable {E ι : Type} [Field E] [NumberField E] [IsTotallyReal E] [Fintype ι] [DecidableEq ι]

/-- The rescaled base form uses the same factor as the integer quadratic
form in the sampler's trace condition. -/
noncomputable def primePowerShearBase (scale : ℕ) (G : Matrix ι ι E) : Matrix ι ι E :=
  (((128*scale : ℕ) : E) * (finrank ℚ E : E)) • G

/-- The variance in the exceptional direction of the rescaled sampler. -/
def primePowerShearVariance (scale n : ℕ) : ℕ := 256*scale*n

noncomputable def primePowerShearWidth (scale : ℕ) (G : Matrix ι ι E) (χ : ι → E) :
    Matrix ι ι E :=
  stretch (primePowerShearBase scale G) χ
    (primePowerShearVariance scale (finrank ℚ E) : E)

omit [IsTotallyReal E] [Fintype ι] [DecidableEq ι] in
theorem primePowerShearBase_map (scale : ℕ) (G : Matrix ι ι E) (v : Place E) :
    (primePowerShearBase scale G).map v =
      (((128*scale*finrank ℚ E : ℕ) : ℝ) • G.map v) := by
  simp only [primePowerShearBase, Matrix.map_smul_ringHom, map_mul, map_natCast, Nat.cast_mul]

omit [IsTotallyReal E] in
theorem primePowerShearWidth_map (scale : ℕ) (G : Matrix ι ι E) (χ : ι → E) (v : Place E) :
    (primePowerShearWidth scale G χ).map v =
      stretch ((primePowerShearBase scale G).map v) (atPlace v χ)
        (primePowerShearVariance scale (finrank ℚ E) : ℝ) := by
  rw [primePowerShearWidth, map_stretch, map_natCast]
  rfl

set_option maxHeartbeats 1250000 in
/-- The Gaussian query built from the corrected quadric has positive
written forms and enough trace slack for the conductor normalization. -/
theorem primePowerShearWidth_valid {S : NLat E ι} {q G : Matrix ι ι E} {χ : ι → E}
    {c b : ℚ} {scale : ℕ} (hp : 0 < scale) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (χ_ne : χ ≠ 0) (integral : S.HasIntegralValues q)
    (dual : χ ∈ dualModule S.carrierModule)
    (pos : TotPos (q + (c : E) • sqf χ))
    (trace : S.TraceCond (fun v => (q + (c : E) • sqf χ).map v) G b)
    (axisBound : ∀ v : Place E, axisVal ((primePowerShearBase scale G).map v) (atPlace v χ) ≤
      (primePowerShearVariance scale (finrank ℚ E) : ℝ)) :
    S.HasIntegralValues (q + sqf χ) ∧ TotPos (q + sqf χ) ∧ TotPos (primePowerShearWidth scale G χ) ∧
      ∑ v : Place E, (((primePowerShearWidth scale G χ).map v)⁻¹ * (q + sqf χ).map v).trace ≤
        3/(256*(scale : ℝ)) := by
  let n := finrank ℚ E
  let w := primePowerShearVariance scale n
  let K := q + (c : E) • sqf χ
  let H := q + sqf χ
  let P := primePowerShearBase scale G
  let Φ := primePowerShearWidth scale G χ
  have pR : (0 : ℝ) < scale := by exact_mod_cast hp
  have npos : 0 < n := finrank_pos
  have nR : (0 : ℝ) < n := by exact_mod_cast npos
  have wpos : 0 < (w : ℝ) := by dsimp [w, primePowerShearVariance]; positivity
  have pPos (v : Place E) : (P.map v).PosDef := by
    rw [primePowerShearBase_map]
    exact (trace.pos v).smul (by positivity)
  have zNe (v : Place E) : atPlace v χ ≠ 0 := mt (atPlace_eq_zero v).1 χ_ne
  have Hle (v : Place E) : K.map v ≤ H.map v ∧ H.map v ≤ K.map v + (1 : ℝ) • sqf (atPlace v χ) := by
    simp only [K, H, Matrix.map_add _ (map_add v), QL.map_ratCast_smul, map_sqf]
    have c₀ : (0 : ℝ) ≤ c := Rat.cast_nonneg.2 hc₀
    have c₁ : (c : ℝ) ≤ 1 := by exact_mod_cast hc₁
    let A := sqf (atPlace v χ)
    have sq : 0 ≤ A := (posSemidef_sqf (atPlace v χ)).nonneg
    have hA : (c : ℝ) • A ≤ A := by
      simpa only [one_smul] using smul_le_smul_of_nonneg_right c₁ sq
    have hB : A ≤ (c : ℝ) • A + A := le_add_of_nonneg_left (smul_nonneg c₀ sq)
    rw [add_assoc, one_smul]
    exact ⟨add_le_add le_rfl hA, add_le_add le_rfl hB⟩
  have hΦ (v : Place E) : (Φ.map v).PosDef := by
    rw [primePowerShearWidth_map]
    exact stretch_posDef (pPos v) (zNe v) wpos
  have localTrace (v : Place E) : ((Φ.map v)⁻¹ * H.map v).trace ≤ ((P.map v)⁻¹ * K.map v).trace + 1/(w : ℝ) := by
    rw [primePowerShearWidth_map]
    exact trace_stretch_inv_mul_le (pPos v) (zNe v) wpos (le_stretch (axisBound v))
      (pos v).posSemidef (Hle v).2
  refine ⟨?_, fun v => (pos v).of_le (Hle v).1, hΦ, ?_⟩
  · intro a ha b hb
    rw [add_mulVec, dotProduct_add, bil_sqf]
    exact (integral a ha b hb).add ((mem_dualModule.1 dual a ha).mul (mem_dualModule.1 dual b hb))
  · have mass := trace.sum_trace_le (c := 128*scale) (by positivity)
    have firstTrace : ∑ v : Place E, ((P.map v)⁻¹ * K.map v).trace ≤ 1 / (128*(scale : ℝ)) := by
      simpa only [P, K, n, primePowerShearBase, Nat.cast_ofNat, Nat.cast_mul] using mass
    calc
      _ ≤ ∑ v : Place E, (((P.map v)⁻¹ * K.map v).trace + 1/(w : ℝ)) :=
        Finset.sum_le_sum fun v _ => localTrace v
      _ = (∑ v : Place E, ((P.map v)⁻¹ * K.map v).trace) + (n : ℝ) / w := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_place,
          nsmul_eq_mul, mul_one_div]
      _ ≤ 1 / (128*(scale : ℝ)) + (n : ℝ) / w := add_le_add firstTrace le_rfl
      _ = _ := by
        dsimp [w, primePowerShearVariance]
        push_cast
        field_simp
        ring

/-- The widened auxiliary Gaussian over an odd-prime-power field has
dual mass at most three halves at the prescribed trace scale. -/
theorem primePowerStretchMass_le {p a t : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (odd : p ≠ 2) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) [IsTotallyReal F] (ht : 0 < t)
    {M : HermitianLattice F ι} [M.Full] {P q : Matrix ι ι F} {χ : ι → F}
    (pos : TotPos P) (nz : χ ≠ 0) {c d : ℚ} (hc : 0 ≤ c) (hd : 0 < d)
    (Kpos : TotPos (q+(c : F) • sqf χ))
    {H : Metric F ι} (hH : H.Over (q+(d : F) • sqf χ))
    (noLine : ∀ X : M.Saturated, moduleRank X.1 = 1 → H.degree X.1 ≤ 0)
    (trace : ∑ v : Place F, (((P.map v)⁻¹ * (q+(c : F) • sqf χ).map v).trace) ≤
      1 / (128 * ((t * p^2 : ℕ) : ℝ)))
    {w : Place F → ℝ} (wpos : ∀ v, 0 < w v)
    (ww : ∀ v : Place F, axisVal (P.map v) (atPlace v χ) +
      (primePowerShearVariance (t*p^2) (finrank ℚ F) : ℝ) * (d : ℝ) / 2 ≤ (w v)^2) :
    (periodStretchMetric pos nz wpos).mass (sharpMod M.carrierModule) ≤ 3/2 := by
  have epos : (0 : ℝ) < (t * p^2 : ℕ) := by exact_mod_cast Nat.mul_pos ht (pow_pos hp.out.pos _)
  have escale : (p : ℝ)^2 ≤ (t * p^2 : ℕ) := by
    push_cast
    exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast Nat.succ_le_iff.mpr ht)
  exact periodStretchMass_le_of_scale epos hp.out.pos
    (fun _ hx => primePowerSmul_mem_of_mem_sharpMod odd root F hx) escale
    pos nz hc hd Kpos hH noLine trace wpos (fun v => by
      simpa [primePowerShearVariance, Nat.cast_mul] using ww v)

end PrimeFiltration
