import Mathlib

namespace SubexponentialFiltration

/-- Uniqueness of the rational entries of the normalized pivot block. The
integer residue of an entry is written by cross-multiplication modulo the split modulus. -/
theorem ratio_eq_of_common_residue {m H z a b c d : ℤ}
    (hH : 0 ≤ H) (hm : 2 * H ^ 2 < m)
    (ha : |a| ≤ H) (hb : 0 < b) (hbH : b ≤ H)
    (hc : |c| ≤ H) (hd : 0 < d) (hdH : d ≤ H)
    (hab : m ∣ z * b - a) (hcd : m ∣ z * d - c) :
    (a : ℚ) / b = (c : ℚ) / d := by
  have hmod : m ∣ a * d - c * b := by
    convert dvd_sub (dvd_mul_of_dvd_left hcd b) (dvd_mul_of_dvd_left hab d) using 1
    ring
  have hlt : |a * d - c * b| < m := by
    calc
      _ ≤ |a * d| + |c * b| := abs_sub _ _
      _ = |a| * d + |c| * b := by rw [abs_mul, abs_mul, abs_of_pos hd, abs_of_pos hb]
      _ ≤ 2 * H ^ 2 := by
        have had := mul_le_mul ha hdH hd.le hH
        have hcb := mul_le_mul hc hbH hb.le hH
        nlinarith
      _ < m := hm
  have hzero : a * d - c * b = 0 := by
    by_contra hne
    exact (not_le_of_gt hlt) (Int.le_abs_of_dvd hne hmod)
  apply (div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast hd.ne')).2
  exact_mod_cast sub_eq_zero.mp hzero

/-- For the correctly lifted local summand, the good estimate maximizes the
score strictly over all wrong lifts. The digit gap may vary by input. -/
theorem correct_digit_of_maximizer {α : Type} (value estimate : α → ℝ)
    {correct candidate : α} {err gap : ℝ} (herr : err < gap)
    (hupper : ∀ wrong, wrong ≠ correct → estimate wrong ≤ value wrong + err)
    (hlower : value correct ≤ estimate correct)
    (hgap : ∀ wrong, wrong ≠ correct → value wrong ≤ value correct - gap)
    (hbest : estimate correct ≤ estimate candidate) :
    candidate = correct := by
  by_contra hne
  linarith [hupper candidate hne, hgap candidate hne]

/-- Select a digit by comparing the rational values returned by the value oracle.
A missing value causes explicit failure. -/
def selectDigit {α : Type} (estimate : α → Option ℚ) (digits : List α) : Option α := do
  let scored ← digits.mapM fun d => (estimate d).map fun score => (d, score)
  (scored.argmax Prod.snd).map Prod.fst

/-- Given a full list of estimates with a strict maximum, the executable
selection returns that digit. No decision over real degrees is performed. -/
theorem selectDigit_eq {α : Type} (estimate : α → ℚ)
    (digits : List α) {correct : α} (hmem : correct ∈ digits)
    (hgt : ∀ d ∈ digits, d ≠ correct → estimate d < estimate correct) :
    selectDigit (some ∘ estimate) digits = some correct := by
  let score := fun d => (d, estimate d)
  have hmap : List.mapM (fun d => ((some ∘ estimate) d).map (fun q => (d, q))) digits =
      some (digits.map score) := by
    change List.mapM (fun d => some (score d)) digits = _
    clear hmem hgt
    induction digits with
    | nil => rfl
    | cons d ds ih => simp [List.mapM_cons, ih]
  unfold selectDigit
  rw [hmap]
  change Option.map Prod.fst ((digits.map score).argmax Prod.snd) = some correct
  have hc : score correct ∈ digits.map score := List.mem_map.mpr ⟨correct, hmem, rfl⟩
  cases hmax : (digits.map score).argmax Prod.snd with
  | none =>
    rw [List.argmax_eq_none] at hmax
    simp [hmax] at hc
  | some p =>
    have hp : p ∈ (digits.map score).argmax Prod.snd := by simp [hmax]
    have hle := List.le_of_mem_argmax hc hp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.argmax_mem hp)
    have he : d = correct := by
      by_contra hne
      exact (not_lt_of_ge hle) (hgt d hd hne)
    simp [score, he]

/-- The rational selector implements the maximum-degree digit test whenever
every returned bound has the one-sided logarithmic accuracy in the manuscript. -/
theorem selectDigit_of_degree_gap {α : Type} (value : α → ℝ) (U : α → ℚ)
    (digits : List α) {correct : α} {err gap : ℝ} (hmem : correct ∈ digits)
    (herr : err < gap) (hpos : ∀ d ∈ digits, 0 < U d)
    (hlower : value correct ≤ Real.log (U correct) / 2)
    (hupper : ∀ d ∈ digits, Real.log (U d) / 2 ≤ value d + err)
    (hgap : ∀ d ∈ digits, d ≠ correct → value d ≤ value correct - gap) :
    selectDigit (some ∘ U) digits = some correct := by
  apply selectDigit_eq U digits hmem
  intro d hd hne
  by_contra! hle
  have hz : (0 : ℝ) < U correct := by exact_mod_cast hpos correct hmem
  have hle' : (U correct : ℝ) ≤ U d := by exact_mod_cast hle
  have hlog := Real.log_le_log hz hle'
  linarith only [hlog, hlower, hupper d hd, hgap d hd hne, herr]

/-- Padding the accepted rational scale preserves the one-sided guarantee.
Accuracy follows when the first accepted scale lies at or before the first
grid point above the true degree. -/
theorem padded_degree_estimate {n X u : ℝ} (hn : 1 ≤ n) (hX : 0 < X)
    (hcert : u ≤ Real.log X / 2 + 1 / (128 * n)) :
    let U := X * (1 + 1 / (32 * n))
    u ≤ Real.log U / 2 ∧
      (Real.log X / 2 ≤ u + 1 / (128 * n) →
        Real.log U / 2 ≤ u + 1 / (32 * n)) := by
  let x : ℝ := 1 / (32 * n)
  have hn₀ : 0 < n := by linarith
  have hx₀ : 0 < x := by dsimp [x]; positivity
  have hx : x ≤ 1 := by
    dsimp [x]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hmin : x / 2 ≤ Real.log (1 + x) := calc
    x / 2 ≤ 2 * x / (x + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_nonneg hx₀.le (sub_nonneg.mpr hx)]
    _ ≤ _ := Real.le_log_one_add_of_nonneg hx₀.le
  have hmax : Real.log (1 + x) ≤ x := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)
    linarith
  have hxquarter : x / 4 = 1 / (128 * n) := by dsimp [x]; ring
  change u ≤ Real.log (X * (1 + x)) / 2 ∧
    (Real.log X / 2 ≤ u + 1 / (128 * n) → Real.log (X * (1 + x)) / 2 ≤ u + x)
  rw [Real.log_mul hX.ne' (by positivity)]
  rw [← hxquarter] at hcert ⊢
  constructor
  · linarith only [hcert, hmin]
  · intro hclose
    linarith only [hclose, hmax, hx₀]

/-- Missing a strict vertex costs at least half its slope gap when both
endpoints of the skipped chord have integral horizontal distance at least one. -/
theorem chord_gap {a b lower upper vertex left right : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hgap : lower ≤ upper)
    (hleft : left ≤ vertex - a * upper)
    (hright : right ≤ vertex + b * lower) :
    (upper - lower) / 2 ≤ vertex - (b * left + a * right) / (a + b) := by
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hab : 0 < a + b := by linarith
  have hfac : a + b ≤ 2 * (a * b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) hb0,
      mul_nonneg ha0 (sub_nonneg.mpr hb)]
  have hchord : b * left + a * right ≤ vertex * (a + b) - a * b * (upper - lower) := by
    nlinarith only [mul_le_mul_of_nonneg_left hleft hb0,
      mul_le_mul_of_nonneg_left hright ha0]
  have hhalf : (upper - lower) / 2 * (a + b) ≤ a * b * (upper - lower) := by
    nlinarith [mul_le_mul_of_nonneg_right hfac (sub_nonneg.mpr hgap)]
  rw [le_sub_comm, div_le_iff₀ hab]
  nlinarith only [hchord, hhalf]

end SubexponentialFiltration
