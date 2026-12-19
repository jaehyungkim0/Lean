import PrimeFiltration.PeriodReset
import PrimeFiltration.PeriodTraceGram
import PrimeFiltration.PeriodImprovementTrial
import QL.Data.Real.Rounding

namespace PrimeFiltration.OneField

open QL Matrix NumberField

/-- A dyadic denominator fine enough for the normalization of a majorant.
The lower eigenvalue bound depends only on the fixed comparison metric. -/
noncomputable def periodNormalizeGrid {n r : ℕ} (p : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (T : WrittenCovariance (n := n) (r := r)) (s : ℚ) : ℕ :=
  2 ^ ceilLog (2*(r : ℚ)*p/(s*periodMetricLower table T))

/-- Keep the integral form and the supplied new majorant bound. Reset
only the comparison matrix, using the dyadic mesh. -/
noncomputable def writtenImprovementNormalize {n r : ℕ} (p : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (T : WrittenCovariance (n := n) (r := r)) (s' : ℚ)
    (c : WrittenCovariance (n := n) (r := r) × WrittenCovariance (n := n) (r := r) × ℚ) :=
  (c.1, resetMetric (periodNormalizeGrid p table T c.2.2) c.2.2 c.2.1 T, s')

theorem periodNormalizeGrid_spec {n r : ℕ} (p : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (T : WrittenCovariance (n := n) (r := r))
    {s : ℚ} (hs : 0 < s) (hτ : 0 < periodMetricLower table T) :
    let Q := periodNormalizeGrid p table T s
    0 < Q ∧ (r : ℝ)*(p/(2*(Q : ℝ))) ≤ s*(periodMetricLower table T : ℝ)/4 := by
  intro Q
  have pos : 0 < Q := by unfold Q periodNormalizeGrid; positivity
  have τpos : (0 : ℝ) < periodMetricLower table T := Rat.cast_pos.2 hτ
  have spos : (0 : ℝ) < s := Rat.cast_pos.2 hs
  refine ⟨pos, ?_⟩
  have low : 2*(r : ℝ)*p/(s*(periodMetricLower table T : ℝ)) ≤ Q := by
    have le := le_two_pow_ceilLog (2*(r : ℚ)*p/(s*periodMetricLower table T))
    change _ ≤ ((periodNormalizeGrid p table T s : ℕ) : ℝ)
    unfold periodNormalizeGrid
    exact_mod_cast le
  rw [div_le_iff₀ (mul_pos spos τpos)] at low
  have hQ : (0 : ℝ) < Q := Nat.cast_pos.2 pos
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 2*Q)]
  nlinarith only [low]

theorem periodNormalizeGrid_poly {Γ : Ctx} {n r p : Γ.ι → ℕ}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {T : ∀ i, WrittenCovariance (n := n i) (r := r i)} {s : Γ.ι → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hp : Poly Γ p) (hT : Poly Γ T)
    (htable : Poly Γ table) (hs : Poly Γ s) :
    Poly Γ fun i => periodNormalizeGrid (p i) (table i) (T i) (s i) := by
  have lo := periodMetricLower_poly hn hr htable hT
  have ratio := ((Poly.const (2 : ℚ)).rat_mul hr.toPoly.rat_natCast).rat_mul hp.rat_natCast
  exact (Poly.const 2).nat_pow (polyU_ceilLog (ratio.rat_div (hs.rat_mul lo)))

theorem writtenImprovementNormalize_poly {Γ : Ctx} {n r p : Γ.ι → ℕ}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {T φ G : ∀ i, WrittenCovariance (n := n i) (r := r i)} {s s' : Γ.ι → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hp : Poly Γ p) (hT : Poly Γ T)
    (htable : Poly Γ table) (hφ : Poly Γ φ) (hG : Poly Γ G) (hs : Poly Γ s) (hs' : Poly Γ s') :
    Poly Γ fun i => writtenImprovementNormalize (p i) (table i) (T i) (s' i) (φ i,G i,s i) := by
  let Q := fun i => periodNormalizeGrid (p i) (table i) (T i) (s i)
  have grid : Poly Γ Q := periodNormalizeGrid_poly hn hr hp hT htable hs
  have reset : Poly Γ fun i => resetMetric (Q i) (s i) (G i) (T i) := by
    let Δ₁ := Γ.all fun i => Fin (r i)
    let Δ₂ := Δ₁.all fun i => Fin (r i.1)
    let Δ₃ := Δ₂.all fun i => Fin (n i.1.1)
    apply Poly.lam (PolyEnum.fin hr)
    apply Poly.lam (Γ := Δ₁) (PolyEnum.fin hr).weaken
    apply Poly.lam (Γ := Δ₂) (PolyEnum.fin hn).weaken.weaken
    dsimp only [resetMetric, roundedEntry, gridNumerator]
    have i : Poly Δ₃ fun v => v.1.1.2.1 := Poly.var.weaken.weaken
    have j : Poly Δ₃ fun v => v.1.2.1 := Poly.var.weaken
    have k : Poly Δ₃ fun v => v.2.1 := Poly.var
    have a := ((hG.weaken.weaken.weaken.app i).app j).app k
    have b := ((hT.weaken.weaken.weaken.app i).app j).app k
    have x := a.rat_add (hs.weaken.weaken.weaken.rat_mul b)
    have q : Poly Δ₃ fun v => (Q v.1.1.1 : ℚ) := grid.weaken.weaken.weaken.rat_natCast
    exact (Poly.const (4/3 : ℚ)).rat_mul
      (((q.rat_mul x).rat_add (Poly.const (1/2 : ℚ))).rat_floor.rat_intCast.rat_div q)
  exact hφ.mk (reset.mk hs')

end PrimeFiltration.OneField
