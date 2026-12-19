import PrimeFiltration.SmoothTotientComputedSketch
import PrimeFiltration.PeriodSketchGrid

namespace PrimeFiltration
open QL QL.P01 QL.Descent Matrix Module NumberField OneField
open scoped MatrixOrder

/-- A grid denominator and a rational coefficient bound that depend only
on the fixed comparison metric and budgets of the sketch. -/
noncomputable def smoothSketchGrid {n r : ℕ} (m Z t c : ℕ) (b : ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : ℕ × ℚ :=
  let caps := tableMetricCaps m b T (tableLatticeIdentity T) U
  let s := sketchBatchSize n (3*Z) t c
  let q := smoothSketchExponent m n r caps.1 caps.2 (sketchRoundLoss s t c b)
  (2^q, n * ((((n*m)^n + 1 : ℕ) : ℚ) * (r * caps.1 + 1 + r)) + 1)

theorem smoothSketchGrid_poly {Γ : Ctx} {m n r Z t c : Γ.ι → ℕ} {b : Γ.ι → ℚ} 
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {U : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hm : Poly Γ m) (hn : PolyU Γ n) (hr : PolyU Γ r) (ht : PolyU Γ t) (hc : Poly Γ c)
    (hs : Poly Γ fun i => sketchBatchSize (n i) (3*Z i) (t i) (c i))
    (hb : Poly Γ b) (hT : Poly Γ T) (hU : Poly Γ U) :
    Poly Γ fun i => smoothSketchGrid (m i) (Z i) (t i) (c i) (b i) (T i) (U i) := by
  have caps := tableMetricCaps_poly hm hb hn hr hT (tableLatticeIdentity_poly hn hr hT) hU
  have loss := sketchRoundLoss_poly hs ht hc hb
  have q := smoothSketchExponent_poly hm hn hr.toPoly caps.fst caps.snd loss
  let plus := (hr.toPoly.rat_natCast.rat_mul caps.fst).rat_add (QL.Poly.const 1)
  let sum := plus.rat_add hr.toPoly.rat_natCast
  have height := ((hn.toPoly.nat_mul hm).nat_pow hn).nat_add (QL.Poly.const 1)
  exact ((QL.Poly.const (2 : ℕ)).nat_pow q).mk
    ((hn.toPoly.rat_natCast.rat_mul ((height.rat_natCast).rat_mul sum)).rat_add (QL.Poly.const 1))

variable {m n r : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {basis : Basis (Fin n) ℤ (𝓞 F)}
    {T : Fin n → Fin n → Fin n → ℚ}

local notation "θ" => basis.localizationLocalization ℚ (nonZeroDivisors ℤ) F

set_option maxHeartbeats 1800000 in
/-- Every possible rounded output from the written covariance is within
the fixed grid bounds. The bound is independent of previous rounds. -/
theorem smoothComputedSketchTrial_onGrid
    (hz : IsPrimitiveRoot ζ m) (D : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ i, D.col i = (hz.powerBasis ℚ).basis.equivFun ((basis i : F) : K))
    (short : ∀ (v : Place F) j, |v (basis j : F)| ≤ m)
    (hT : IsMultiplicationTable θ T)
    (v₀ : Place F) (Z t c : ℕ)
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (b : ℚ) (hb : 0 < b)
    (pos : ∀ v : Place F, ((U.map (θ).equivFun.symm).map v).PosDef)
    (psd : ∀ v : Place F, ((B.map (θ).equivFun.symm).map v).PosSemidef)
    (upper : ∀ v : Place F, (B.map (θ).equivFun.symm).map v ≤ (b : ℝ) • (U.map (θ).equivFun.symm).map v) :
    let grid := smoothSketchGrid m Z t c b T U
    let trial := smoothComputedSketchTrial m Z t c b D T B U
    ∀ bits l j a, OnSketchGrid grid (trial.2 bits l j a) := by
  let caps := tableMetricCaps m b T (tableLatticeIdentity T) U
  let s := sketchBatchSize n (3*Z) t c
  let q := smoothSketchExponent m n r caps.1 caps.2 (sketchRoundLoss s t c b)
  let Q := 2^q
  have Q0 : 0 < Q := by dsimp [Q]; positivity
  have br : (0 : ℝ) < b := Rat.cast_pos.2 hb
  have hs := (sketchBatchSize_spec n (3*Z) t c br).1
  obtain ⟨g0, _, diag, _⟩ := tableMetricCaps_spec (p := m) (by simpa only [Basis.localizationLocalization_apply] using short) hT _ U (tableLatticeIdentity_correct hT) pos b hb.le
  obtain ⟨_, _, grid⟩ := smoothPrecisionTrial_failure hz F basis D cols short T hT v₀ B psd q Q Q0 hs
    (fun v => (U.map (θ).equivFun.symm).map v) (H := 0) (loss := 0) (ε := 1)
    (by exact_mod_cast g0) le_rfl le_rfl br (by norm_num) (by norm_num) upper diag
    (fun _ => ∅) (fun _ => ∅) 0 (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)
  dsimp only
  have trialEq : smoothComputedSketchTrial m Z t c b D T B U =
      smoothPrecisionTrial m q Q s D T B := by
    rfl
  rw [trialEq]
  intro bits l j a
  obtain ⟨z,eq,le⟩ := grid bits l j a
  rw [eq]
  unfold OnSketchGrid smoothSketchGrid
  change (z / (Q : ℚ) : ℚ).den ≤ Q ∧ |(z / (Q : ℚ) : ℚ)| ≤ n * ((((n*m)^n + 1 : ℕ) : ℚ) * (r * caps.1 + 1 + r)) + 1
  constructor
  · apply Rat.den_le_of_mul_eq Q0
    field_simp [show (Q : ℚ) ≠ 0 by exact_mod_cast Q0.ne']
  · have gR : (0 : ℝ) ≤ caps.1 := by exact_mod_cast g0
    have root : √((r : ℝ) * caps.1) ≤ (r : ℝ) * caps.1 + 1 :=
      (Real.sqrt_le_left (by positivity)).2 (by nlinarith [sq_nonneg ((r : ℝ) * caps.1)])
    let h : ℝ := ((n : ℝ)*m)^n + 1
    have h0 : 0 ≤ h := by dsimp [h]; positivity
    change |(z : ℝ)| ≤ (Q : ℝ) * ((n : ℝ) * (h * (√((r : ℝ)*caps.1) + r))) + 1/2 at le
    have Qone : (1 : ℝ) ≤ Q := by exact_mod_cast Q0
    have bound : |(z : ℝ) / Q| ≤ (n : ℝ) * (h * ((r : ℝ) * caps.1 + 1 + r)) + 1 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < Q by positivity), div_le_iff₀ (by positivity)]
      refine le.trans ?_
      calc
        _ ≤ (Q : ℝ) * ((n : ℝ) * (h * ((r : ℝ) * caps.1 + 1 + r))) + 1 := by gcongr; first | exact root | norm_num
        _ ≤ _ := by nlinarith only [Qone]
    apply (Rat.cast_le (K := ℝ)).1
    simpa only [h, Rat.cast_abs, Rat.cast_div, Rat.cast_intCast, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Rat.cast_natCast,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_add, Rat.cast_one] using bound

end PrimeFiltration
