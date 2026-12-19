import PrimeFiltration.PeriodQuadricResult
import PrimeFiltration.PeriodQuadricScales
import QL.P01.DescentSetup.Forms

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix NumberField Module
open scoped MatrixOrder

variable {E ι : Type} [Field E] [NumberField E] [IsTotallyReal E] [Fintype ι] [DecidableEq ι]

/-- Base metric for the conductor-scaled improvement sampler. -/
noncomputable def periodShearBase (p : ℕ) (G : Matrix ι ι E) : Matrix ι ι E :=
  ((((128*p^2 : ℕ) : E) * (finrank ℚ E : E)) : E) • G

/-- Variance in the exceptional direction normal to the kernel of the
rounded flag functional. -/
def periodShearVariance (p n : ℕ) : ℕ := 256*p^2*n

noncomputable def periodShearWidth (p : ℕ) (G : Matrix ι ι E) (χ : ι → E) : Matrix ι ι E :=
  stretch (periodShearBase p G) χ (periodShearVariance p (finrank ℚ E) : E)

omit [IsTotallyReal E] [Fintype ι] [DecidableEq ι] in
theorem periodShearBase_map (p : ℕ) (G : Matrix ι ι E) (v : Place E) :
    (periodShearBase p G).map v = (((128*p^2*finrank ℚ E : ℕ) : ℝ) • G.map v) := by
  simp only [periodShearBase, Matrix.map_smul_ringHom, map_mul, map_natCast, Nat.cast_mul]

omit [IsTotallyReal E] in
theorem periodShearWidth_map (p : ℕ) (G : Matrix ι ι E) (χ : ι → E) (v : Place E) :
    (periodShearWidth p G χ).map v = stretch ((periodShearBase p G).map v) (atPlace v χ)
      (periodShearVariance p (finrank ℚ E) : ℝ) := by
  rw [periodShearWidth, map_stretch]
  rw [map_natCast]
  rfl

omit [NumberField E] [IsTotallyReal E] [Fintype ι] [DecidableEq ι] in
theorem periodQuadricChiSq_eq {I μ : ℚ} (Θ : ℕ) (hΘ : 0 < Θ) (hμ : 0 < μ)
    (hI : I = (Θ : ℚ)^12 * μ) (χ : ι → E) [CharZero E] :
    ((μ^2 : ℚ) : E) • sqf (periodQuadricPsi I χ) =
      (((1/((Θ : ℚ)^12)^2) : ℚ) : E) • sqf χ := by
  have hΘq : (0 : ℚ) < Θ := by exact_mod_cast hΘ
  change ((μ^2 : ℚ) : E) • Matrix.vecMulVec (((1/I : ℚ) : E) • χ) (((1/I : ℚ) : E) • χ) = _
  rw [smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul,
    ← Rat.cast_mul, ← Rat.cast_mul]
  congr 1
  rw [hI]
  field_simp

set_option maxHeartbeats 1250000 in
/-- The Gaussian query built from the corrected quadric has positive
written forms and enough trace slack for the conductor normalization. -/
theorem periodShearWidth_valid {S : NLat E ι} {q G : Matrix ι ι E} {χ : ι → E}
    {c b : ℚ} {p : ℕ} (hp : 0 < p) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (χ_ne : χ ≠ 0) (integral : S.HasIntegralValues q)
    (dual : χ ∈ dualModule S.carrierModule)
    (pos : TotPos (q + (c : E) • sqf χ))
    (trace : S.TraceCond (fun v => (q + (c : E) • sqf χ).map v) G b)
    (axisBound : ∀ v : Place E, axisVal ((periodShearBase p G).map v) (atPlace v χ) ≤
      (periodShearVariance p (finrank ℚ E) : ℝ)) :
    S.HasIntegralValues (q + sqf χ) ∧ TotPos (q + sqf χ) ∧ TotPos (periodShearWidth p G χ) ∧
      ∑ v : Place E, (((periodShearWidth p G χ).map v)⁻¹ * (q + sqf χ).map v).trace ≤
        1/(2^6*(p : ℝ)^2) := by
  let n := finrank ℚ E
  let w := periodShearVariance p n
  let K := q + (c : E) • sqf χ
  let H := q + sqf χ
  let P := periodShearBase p G
  let Φ := periodShearWidth p G χ
  have pR : (0 : ℝ) < p := by exact_mod_cast hp
  have npos : 0 < n := finrank_pos
  have nR : (0 : ℝ) < n := by exact_mod_cast npos
  have wpos : 0 < (w : ℝ) := by dsimp [w, periodShearVariance]; positivity
  have pPos (v : Place E) : (P.map v).PosDef := by
    rw [periodShearBase_map]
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
    rw [periodShearWidth_map]
    exact stretch_posDef (pPos v) (zNe v) wpos
  have localTrace (v : Place E) : ((Φ.map v)⁻¹ * H.map v).trace ≤ ((P.map v)⁻¹ * K.map v).trace + 1/(w : ℝ) := by
    rw [periodShearWidth_map]
    exact trace_stretch_inv_mul_le (pPos v) (zNe v) wpos (le_stretch (axisBound v))
      (pos v).posSemidef (Hle v).2
  refine ⟨?_, fun v => (pos v).of_le (Hle v).1, hΦ, ?_⟩
  · intro a ha b hb
    rw [add_mulVec, dotProduct_add, bil_sqf]
    exact (integral a ha b hb).add ((mem_dualModule.1 dual a ha).mul (mem_dualModule.1 dual b hb))
  · have mass := trace.sum_trace_le (c := 128*p^2) (by positivity)
    have firstTrace : ∑ v : Place E, ((P.map v)⁻¹ * K.map v).trace ≤ 1 / (128*(p : ℝ)^2) := by
      simpa only [P, K, n, periodShearBase, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow] using mass
    calc
      _ ≤ ∑ v : Place E, (((P.map v)⁻¹ * K.map v).trace + 1/(w : ℝ)) :=
        Finset.sum_le_sum fun v _ => localTrace v
      _ = (∑ v : Place E, ((P.map v)⁻¹ * K.map v).trace) + (n : ℝ) / w := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_place,
          nsmul_eq_mul, mul_one_div]
      _ ≤ 1 / (128*(p : ℝ)^2) + (n : ℝ) / w := add_le_add firstTrace le_rfl
      _ ≤ _ := by
        dsimp [w, periodShearVariance]
        push_cast
        field_simp
        nlinarith

end PrimeFiltration.OneField
