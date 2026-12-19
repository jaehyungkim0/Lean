import PrimeFiltration.PeriodSketchBatch
import QLStatement.P01.Text.Three.Descent

namespace PrimeFiltration.OneField
open QL QL.Descent Real

/-- Reserve rational slack for both exact acceptance caps. -/
noncomputable def sketchRoundLoss (s t c : ℕ) (b : ℚ) : ℚ :=
  min 1 (min (sketchBound s b / (4 * 2^t))
    (b / (64 * (c+1) * (2 * (s*b+1) + 1))))

theorem sketchBound_poly {Γ : Ctx} {s : Γ.ι → ℕ} {b : Γ.ι → ℚ}
    (hs : Poly Γ s) (hb : Poly Γ b) :
    Poly Γ fun i => sketchBound (s i) (b i) := by
  let h := hs.rat_natCast.rat_mul hb
  exact (Poly.const (2 : ℚ)).rat_zpow ((Poly.const 4).rat_log h) (PBd.rat_log h)

theorem sketchRoundLoss_poly {Γ : Ctx} {s t c : Γ.ι → ℕ} {b : Γ.ι → ℚ}
    (hs : Poly Γ s) (ht : PolyU Γ t) (hc : Poly Γ c) (hb : Poly Γ b) :
    Poly Γ fun i => sketchRoundLoss (s i) (t i) (c i) (b i) := by
  have hρ := sketchBound_poly hs hb
  have p2 := (Poly.const (2 : ℚ)).rat_pow ht
  unfold sketchRoundLoss
  poly

private theorem sketchBound_square {s : ℕ} {b : ℚ} (hb : 0 < (s : ℚ) * b) :
    0 < sketchBound s b ∧ (s : ℚ) * b / 4 < sketchBound s b ^ 2 ∧
      sketchBound s b ^ 2 ≤ (s : ℚ) * b := by
  have sq_eq : sketchBound s b ^ 2 = (4 : ℕ) ^ Int.log 4 ((s : ℚ)*b) := by
    rw [sketchBound, sq, ← mul_zpow]
    norm_num
  have lt := Int.lt_zpow_succ_log_self (b := 4) (by norm_num) ((s : ℚ)*b)
  rw [zpow_add_one₀ (by norm_num), ← sq_eq] at lt
  exact ⟨by unfold sketchBound; positivity, (div_lt_iff₀ (by norm_num)).2 lt,
    sq_eq ▸ Int.zpow_log_le_self (by norm_num) hb⟩

/-- The cutoff, tolerance and rational loss leave room for both acceptance
tests. The squared lift cap also satisfies the later covariance bound. -/
theorem sketchRoundLoss_spec {s : ℕ} (t c : ℕ) {b : ℚ} (hs : 0 < s) (hb : 0 < b) :
    let ρ := sketchBound s b
    let d := sketchRoundLoss s t c b
    let H := √((s : ℝ)*(b : ℝ)) / 2^(t+2)
    let ε := (128*((c : ℝ)+1))⁻¹
    0 < d ∧ ρ^2 ≤ s*b ∧
      (H + (d : ℝ)) * 2^t ≤ (ρ : ℝ) ∧
      c * (√2 * ε * (b : ℝ) + (d : ℝ) * (2*H + d)) ≤ (b : ℝ)/2^5 := by
  let ρ := sketchBound s b
  let d := sketchRoundLoss s t c b
  let x := (s : ℝ)*(b : ℝ)
  let H := √x / 2^(t+2)
  let C := (c : ℝ)+1
  let ε := (128*C)⁻¹
  let D := 64 * C * (2*(x+1)+1)
  have br : (0 : ℝ) < b := by exact_mod_cast hb
  have xr : 0 < x := mul_pos (by exact_mod_cast hs) br
  have C0 : 0 < C := by dsimp [C]; positivity
  have D0 : 0 < D := by dsimp [D, x]; positivity
  have mulp : (0 : ℚ) < s*b := by positivity
  obtain ⟨ρ0, ρtight, ρupper⟩ := sketchBound_square mulp
  have ρr : (0 : ℝ) < ρ := Rat.cast_pos.mpr ρ0
  have loss_pos : 0 < d := by
    dsimp only [d, sketchRoundLoss]
    exact lt_min (by norm_num) (lt_min (div_pos ρ0 (by positivity)) (div_pos hb (by positivity)))
  have dr : (0 : ℝ) < d := Rat.cast_pos.mpr loss_pos
  have d1 : (d : ℝ) ≤ 1 := by
    have raw : d ≤ (1 : ℚ) := min_le_left 1 _
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 raw
  have dρ : (d : ℝ) ≤ (ρ : ℝ)/(4*2^t) := by
    exact_mod_cast (le_trans (min_le_right 1 _) (min_le_left _ _) : d ≤ ρ/(4*2^t))
  have dCov : (d : ℝ) ≤ (b : ℝ) / D := by
    have raw : d ≤ b / (64 * (c+1) * (2*(s*b+1)+1)) :=
      (min_le_right 1 _).trans (min_le_right _ _)
    have h := (Rat.cast_le (K := ℝ)).2 raw
    simpa only [D, C, x, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
      Rat.cast_ofNat, Rat.cast_one] using h
  have root_small : √x ≤ 2*(ρ : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    have strict : x/4 < (ρ : ℝ)^2 := by
      simpa only [x, ρ, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_pow]
        using (Rat.cast_lt (K := ℝ)).2 ρtight
    nlinarith
  have Hbound : H ≤ x+1 := by
    have root : √x ≤ x+1 := (Real.sqrt_le_left (by positivity)).2 (by nlinarith [sq_nonneg x])
    exact (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num))).trans root
  refine ⟨loss_pos, ρupper, ?_, ?_⟩
  · change (H + (d : ℝ)) * (2 : ℝ)^t ≤ (ρ : ℝ)
    have hH : H * (2 : ℝ)^t ≤ (ρ : ℝ)/2 := by
      dsimp only [H]
      rw [pow_add]
      calc
        _ = √x / 4 := by field_simp; norm_num
        _ ≤ _ := by linarith
    have hloss : (d : ℝ) * (2 : ℝ)^t ≤ (ρ : ℝ)/4 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
      nlinarith only [(le_div_iff₀ (by positivity : (0 : ℝ) < 4*2^t)).1 dρ]
    rw [add_mul]
    linarith
  · change (c : ℝ) * (√2 * ε * (b : ℝ) + (d : ℝ) * (2*H + d)) ≤ (b : ℝ)/2^5
    have first : √2 * ε * (b : ℝ) ≤ (b : ℝ) / (64*C) := by
      have root2 : √(2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
      calc
        _ ≤ 2 * ε * (b : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right root2 (by positivity)) br.le
        _ = _ := by dsimp [ε]; ring
    have second : (d : ℝ) * (2*H + d) ≤ (b : ℝ) / (64*C) := by
      have err : 2*H + (d : ℝ) ≤ 2*(x+1)+1 := by linarith
      refine (mul_le_mul dCov err (by dsimp [H]; positivity) (div_nonneg br.le D0.le)).trans_eq ?_
      dsimp only [D]
      field_simp [show 0 < 2*(x+1)+1 by positivity]
    have larger : (c : ℝ) ≤ C := by dsimp [C]; linarith
    calc
      _ ≤ C * ((b : ℝ)/(64*C) + (b : ℝ)/(64*C)) := by
        exact mul_le_mul larger (add_le_add first second)
          (by dsimp [H,ε]; positivity) C0.le
      _ = _ := by field_simp; ring

end PrimeFiltration.OneField
