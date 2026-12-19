import SubexponentialFiltration.Reconstruction
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SubexponentialFiltration

/-- Rational continuation of the continued-fraction recurrence.
For an integer value, the tail is zero and further convergents stay constant. -/
def ratConvergent : ℚ → ℕ → ℚ
  | x, 0 => ⌊x⌋
  | x, n + 1 => ⌊x⌋ + (ratConvergent (Int.fract x)⁻¹ n)⁻¹

theorem ratConvergent_eq (x : ℚ) (n : ℕ) :
    ratConvergent x n = (x : ℝ).convergent n := by
  induction n generalizing x with
  | zero => simp [ratConvergent]
  | succ n ih =>
    rw [ratConvergent, Real.convergent_succ, ih, Rat.cast_inv, Rat.cast_fract]
    simp

/-- A bounded fraction with the supplied residue occurs among the candidates
obtained by subtracting the convergents of `z / m` and multiplying by `m`.
This is the completeness step for a continued-fraction search. -/
theorem residue_has_convergent {z m a b H : ℤ}
    (hb : 0 < b) (hbH : b ≤ H) (ha : |a| ≤ H) (hm : 2 * H ^ 2 < m)
    (hmod : m ∣ z * b - a) :
    ∃ n, ((z : ℚ) / m - ratConvergent ((z : ℚ) / m) n) * m = (a : ℚ) / b := by
  have H0 : 0 ≤ H := hb.le.trans hbH
  have hm0 : 0 < m := by nlinarith
  obtain ⟨j, hj⟩ := hmod
  let q : ℚ := (j : ℚ) / b
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hH : (0 : ℝ) ≤ H := by exact_mod_cast H0
  have hjR : (z : ℝ) * b - a = m * j := by exact_mod_cast hj
  have hq : (((z : ℚ) / m : ℚ) : ℝ) - q = (a : ℝ) / ((m : ℝ) * b) := by
    push_cast [q]
    field_simp
    linarith only [hjR]
  have hden0 : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hdvd : ((q.den : ℕ) : ℤ) ∣ b := by
    simpa [q, Rat.divInt_eq_div] using Rat.den_dvd j b
  have hden : (q.den : ℝ) ≤ b := by exact_mod_cast Int.le_of_dvd hb hdvd
  have hmax : (2 : ℝ) * (H : ℝ) ^ 2 < m := by exact_mod_cast hm
  have hab : |(a : ℝ)| * b ≤ (H : ℝ) ^ 2 := by
    have ha' : |(a : ℝ)| ≤ H := by exact_mod_cast ha
    have hb' : (b : ℝ) ≤ H := by exact_mod_cast hbH
    nlinarith [mul_le_mul ha' hb' hbR.le hH]
  have happ : |(((z : ℚ) / m : ℚ) : ℝ) - q| < 1 / (2 * (q.den : ℝ) ^ 2) := calc
    _ = |(a : ℝ)| / ((m : ℝ) * b) := by rw [hq, abs_div, abs_of_pos (mul_pos hmR hbR)]
    _ < 1 / (2 * (b : ℝ) ^ 2) := by
      rw [div_lt_div_iff₀ (mul_pos hmR hbR) (by positivity)]
      calc
        _ = (2 * (|(a : ℝ)| * b)) * b := by ring
        _ < (m : ℝ) * b := mul_lt_mul_of_pos_right (by linarith only [hab, hmax]) hbR
        _ = _ := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hden) (show 0 ≤ (b : ℝ) + q.den by linarith)]
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent happ
  use n
  rw [ratConvergent_eq, ← hn]
  have hcast : (((z : ℚ) / m - q) * m : ℚ) = (a : ℚ) / b := by
    apply Rat.cast_injective (α := ℝ)
    push_cast at hq ⊢
    rw [hq]
    field_simp
  exact hcast

/-- The exact acceptance test for a pivot entry in lowest terms. -/
def FitsResidue (z m H : ℤ) (value : ℚ) : Prop :=
  |value.num| ≤ H ∧ (value.den : ℤ) ≤ H ∧ m ∣ z * (value.den : ℤ) - value.num

instance (z m H : ℤ) (value : ℚ) : Decidable (FitsResidue z m H value) := by
  unfold FitsResidue
  infer_instance

/-- Search a bounded prefix of the rational continued fraction. -/
def recoverResidue (fuel : ℕ) (z m H : ℤ) : Option ℚ :=
  ((List.range fuel).map fun i => ((z : ℚ) / m - ratConvergent ((z : ℚ) / m) i) * m).find?
    fun value => decide (FitsResidue z m H value)

/-- An accepted fraction is the unique bounded fraction with this residue. -/
theorem fitsResidue_unique {z m H : ℤ} {q q' : ℚ} (hm : 2 * H ^ 2 < m)
    (hq : FitsResidue z m H q) (hq' : FitsResidue z m H q') : q = q' := by
  have hqpos : (0 : ℤ) < q.den := by exact_mod_cast q.pos
  have hq'pos : (0 : ℤ) < q'.den := by exact_mod_cast q'.pos
  have hH : 0 ≤ H := hqpos.le.trans hq.2.1
  have he := ratio_eq_of_common_residue hH hm hq.1 hqpos hq.2.1 hq'.1 hq'pos hq'.2.1 hq.2.2 hq'.2.2
  simpa only [Rat.cast_intCast, Rat.num_div_den, Int.cast_natCast] using he

private theorem found_fits {z m H : ℤ} {q : ℚ} {candidates : List ℚ}
    (h : candidates.find? (fun value => decide (FitsResidue z m H value)) = some q) :
    FitsResidue z m H q := by
  have he : (fun value : ℚ => decide (FitsResidue z m H value)) q = true :=
    List.find?_some (p := fun value => decide (FitsResidue z m H value)) (a := q) h
  exact of_decide_eq_true he

theorem recoverResidue_sound {fuel : ℕ} {z m H : ℤ} {q : ℚ}
    (h : recoverResidue fuel z m H = some q) : FitsResidue z m H q :=
  found_fits h

theorem recoverResidue_complete {fuel : ℕ} {z m H : ℤ} {q : ℚ}
    (hm : 2 * H ^ 2 < m) (hq : FitsResidue z m H q)
    (hcovers : ∃ i < fuel, ((z : ℚ) / m - ratConvergent ((z : ℚ) / m) i) * m = q) :
    recoverResidue fuel z m H = some q := by
  rcases hres : recoverResidue fuel z m H with _ | value
  · obtain ⟨i, hi, hiq⟩ := hcovers
    unfold recoverResidue at hres
    have hmem :
        q ∈ (List.range fuel).map (fun i => ((z : ℚ) / m - ratConvergent ((z : ℚ) / m) i) * m) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, hiq⟩
    have hbad := List.find?_eq_none.mp hres q hmem
    simp [hq] at hbad
  · congr 1
    exact fitsResidue_unique hm (recoverResidue_sound hres) hq

end SubexponentialFiltration
