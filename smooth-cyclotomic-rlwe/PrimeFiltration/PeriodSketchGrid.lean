import PrimeFiltration.PeriodSketchFromMetric

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Descent Matrix Module NumberField
open scoped MatrixOrder

/-- A grid denominator and a rational coefficient bound that depend only
on the fixed comparison metric and budgets of the sketch. -/
noncomputable def sketchGrid {n r : ℕ} (p Z t c : ℕ) (b : ℚ) (cells : List (List ℕ))
    (U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : ℕ × ℚ :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let caps := periodMetricCaps p b T U
  let s := sketchBatchSize n (3*Z) t c
  let q := sketchBudgetExponent p n r caps.1 caps.2 (sketchRoundLoss s t c b)
  (2^q, n * (3 * (r * caps.1 + 1 + r)) + 1)

/-- Each coordinate has denominator at most that of the fixed grid and
absolute value at most the fixed radius. -/
def OnSketchGrid (grid : ℕ × ℚ) (a : ℚ) : Prop :=
  a.den ≤ grid.1 ∧ |a| ≤ grid.2

theorem sketchGrid_poly {Γ : Ctx} {p n r Z t c : Γ.ι → ℕ} {b : Γ.ι → ℚ} {cells : Γ.ι → List (List ℕ)}
    {U : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hr : PolyU Γ r) (ht : PolyU Γ t) (hc : Poly Γ c)
    (hs : Poly Γ fun i => sketchBatchSize (n i) (3*Z i) (t i) (c i))
    (hb : Poly Γ b) (hCells : Poly Γ cells) (hU : Poly Γ U) :
    Poly Γ fun i => sketchGrid (p i) (Z i) (t i) (c i) (b i) (cells i) (U i) := by
  have T := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have caps := periodMetricCaps_poly hp hb hn hr T hU
  have loss := sketchRoundLoss_poly hs ht hc hb
  have q := sketchBudgetExponent_poly hp hn.toPoly hr.toPoly caps.fst caps.snd loss
  let plus := (hr.toPoly.rat_natCast.rat_mul caps.fst).rat_add (Poly.const 1)
  let sum := plus.rat_add hr.toPoly.rat_natCast
  exact ((Poly.const (2 : ℕ)).nat_pow q).mk
    ((hn.toPoly.rat_natCast.rat_mul ((Poly.const 3).rat_mul sum)).rat_add (Poly.const 1))

theorem onSketchGrid_small {Γ : Ctx} {grid : Γ.ι → ℕ × ℚ} (hGrid : Poly Γ grid) :
    Small Γ (fun _ => ℚ) (fun i q => OnSketchGrid (grid i) q) := by
  refine (Small.rat hGrid.fst.un_size.bd hGrid.snd.rat_natCeil.un_size.bd).mono ?_
  intro i q h
  refine ⟨h.1.trans (Nat.lt_size_self _).le, h.2.trans ?_⟩
  exact (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_size_self ⌈(grid i).2⌉₊).le)

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1400000 in
/-- Every possible rounded output from the written covariance is within
the fixed grid bounds. The bound is independent of previous rounds. -/
theorem computedSketchTrial_onGrid
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : Place F) (Z t c : ℕ)
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (b : ℚ) (hb : 0 < b)
    (pos : ∀ v : Place F, ((U.map θ.equivFun.symm).map v).PosDef)
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef)
    (upper : ∀ v : Place F, (B.map θ.equivFun.symm).map v ≤ (b : ℝ) • (U.map θ.equivFun.symm).map v) :
    let grid := sketchGrid p Z t c b (writeCells A) U
    let trial := computedSketchTrial p Z t c b (writeCells A) B U
    ∀ bits l j a, OnSketchGrid grid (trial.2 bits l j a) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let caps := periodMetricCaps p b T U
  let s := sketchBatchSize n (3*Z) t c
  let q := sketchBudgetExponent p n r caps.1 caps.2 (sketchRoundLoss s t c b)
  let Q := 2^q
  have Q0 : 0 < Q := by dsimp [Q]; positivity
  have br : (0 : ℝ) < b := Rat.cast_pos.2 hb
  have hs := (sketchBatchSize_spec n (3*Z) t c br).1
  obtain ⟨g0, _, diag, _⟩ := periodMetricCaps_spec hz pres size realField U pos b hb.le
  obtain ⟨_, _, grid⟩ := precisionPeriodTrial_failure hz pres size realField v₀ B psd q Q Q0 hs
    (fun v => (U.map θ.equivFun.symm).map v) (H := 0) (loss := 0) (ε := 1)
    (by exact_mod_cast g0) le_rfl le_rfl br (by norm_num) (by norm_num) upper diag
    (fun _ => ∅) (fun _ => ∅) 0 (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)
  dsimp only
  have trialEq : computedSketchTrial p Z t c b (writeCells A) B U =
      precisionPeriodTrial p q Q s (writeCells A) B := by
    unfold computedSketchTrial
    rw [readPeriodCells_write]
  rw [trialEq]
  intro bits l j a
  obtain ⟨z,eq,le⟩ := grid bits l j a
  rw [eq]
  unfold OnSketchGrid sketchGrid
  rw [readPeriodCells_write]
  change (z / (Q : ℚ) : ℚ).den ≤ Q ∧ |(z / (Q : ℚ) : ℚ)| ≤ n * (3 * (r * caps.1 + 1 + r)) + 1
  constructor
  · apply Rat.den_le_of_mul_eq Q0
    field_simp [show (Q : ℚ) ≠ 0 by exact_mod_cast Q0.ne']
  · have gR : (0 : ℝ) ≤ caps.1 := by exact_mod_cast g0
    have root : √((r : ℝ) * caps.1) ≤ (r : ℝ) * caps.1 + 1 :=
      (Real.sqrt_le_left (by positivity)).2 (by nlinarith [sq_nonneg ((r : ℝ) * caps.1)])
    change |(z : ℝ)| ≤ (Q : ℝ) * ((n : ℝ) * (3 * (√((r : ℝ)*caps.1) + r))) + 1/2 at le
    have Qone : (1 : ℝ) ≤ Q := by exact_mod_cast Q0
    have bound : |(z : ℝ) / Q| ≤ (n : ℝ) * (3 * ((r : ℝ) * caps.1 + 1 + r)) + 1 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < Q by positivity), div_le_iff₀ (by positivity)]
      refine le.trans ?_
      calc
        _ ≤ (Q : ℝ) * ((n : ℝ) * (3 * ((r : ℝ) * caps.1 + 1 + r))) + 1 := by gcongr; first | exact root | norm_num
        _ ≤ _ := by nlinarith only [Qone]
    exact_mod_cast bound

end PrimeFiltration.OneField
