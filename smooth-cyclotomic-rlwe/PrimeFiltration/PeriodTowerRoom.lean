import PrimeFiltration.PeriodSchedulerSetting
import QL.P01.Approx.Output
import QL.P01.Counts.Elementary.Pieces

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot Real

theorem periodCalibration_log {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    log (2 * (periodCalibration p n : ℝ)) =
      21 * log 2 + log (p : ℝ) + 2 * log (n : ℝ) +
        4 * (periodTowerPrimeBound p : ℝ)^2 * log 2 := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  change log (2 * ↑(2^20 * p * n^2 * 2^(4*(periodTowerPrimeBound p)^2) : ℕ)) = _
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [log_mul two_ne_zero (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (pow_ne_zero _ n0.ne'), log_mul (by positivity) p0.ne']
  simp only [log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- The enumeration room for one calibrated scheduler is exponential in
the same smoothness parameter used in the filtration target. The rank
factor bounds both the top rank and every rank twice a tower prime. -/
theorem periodTowerRoom_le [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (k : ℕ) : ∃ C : ℕ, ∀ {p n δ b : ℕ} {η : ℚ}, 0 < p → 0 < n → n ≤ p →
      periodTowerPrimeBound p ≤ b → 2 ≤ b → δ ≤ max k 2 * b →
      (ok : ParOk (periodCalibration p n, δ, η)) →
      (1 : ℝ) / (η : ℝ) ≤ 4 * p →
      (room δ (2 * (periodSchedulerSetting ok).D) : ℝ) ≤
        exp (C * ((b : ℝ)^2 * log (2 * p) + (b : ℝ)^4)) := by
  let R := max k 2
  refine ⟨1 + R^2 + (Const.CM + 4) * R^2 * 27 +
    (Const.CM + 4) * R^2 * 4 + Const.CD * R^4, ?_⟩
  intro p n δ b η hp hn np b0 hb rd ok hη
  let N := periodCalibration p n
  let P := periodSchedulerSetting ok
  let E := (Const.CM + 4) * δ^2
  let G := Const.CD * δ^4
  let X := ((2 * (N : ℝ) / (η : ℝ))^E * (2 : ℝ)^G)
  let L := log (2 * (p : ℝ))
  let S := (b : ℝ)^2 * L + (b : ℝ)^4
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast ok.one_le
  have b1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have L0 : 0 ≤ L := log_nonneg (by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith)
  have l2 : log 2 ≤ L := log_le_log (by norm_num) (by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith)
  have l2one : log 2 ≤ 1 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have b4 : (1 : ℝ) ≤ (b : ℝ)^4 := one_le_pow₀ b1
  have S1 : 1 ≤ S := by
    exact b4.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) L0))
  have s2 : (b : ℝ)^2 * L ≤ S := le_add_of_nonneg_right (by positivity)
  have s4 : (b : ℝ)^4 ≤ S := le_add_of_nonneg_left (mul_nonneg (by positivity) L0)
  have base : (1 : ℝ) ≤ 2 * (N : ℝ) / (η : ℝ) :=
    (le_div_iff₀ ok.cast_pos).2 (by linarith [ok.cast_le_one])
  have X1 : 1 ≤ X := by
    simpa only [one_mul] using mul_le_mul (one_le_pow₀ base (n := E))
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := G)) (by norm_num) (by positivity)
  have roomBound : room δ (2 * P.D) ≤ 2^(δ^2) * mDim N δ η := by
    have h : 2 * P.D + 2 ≤ 2 * (2 * P.D + 1) := by omega
    unfold room
    exact (Nat.pow_le_pow_left h _).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _
        ((Nat.le_mul_of_pos_left _ (show 0 < N from ok.one_le)).trans P.mul_pow_le_mDim))
  have ceil : (mDim N δ η : ℝ) ≤ 2 * X := by
    change (↑⌈X⌉₊ : ℝ) ≤ _
    linarith [Nat.ceil_lt_add_one (show 0 ≤ X by linarith)]
  have Rroom : (room δ (2 * P.D) : ℝ) ≤ (2 : ℝ)^(δ^2) * (2 * X) :=
    (by exact_mod_cast roomBound : _ ≤ (2 : ℝ)^(δ^2) * (mDim N δ η : ℝ)).trans
      (mul_le_mul_of_nonneg_left ceil (by positivity))
  refine Rroom.trans ((log_le_log_iff (by positivity) (exp_pos _)).1 ?_)
  rw [log_exp, log_mul (by positivity) (by positivity), log_mul two_ne_zero (by positivity), log_pow]
  have ratio : log (2 * (N : ℝ) / (η : ℝ)) ≤ 27 * L + 4*(b : ℝ)^2 := by
    rw [log_div (by positivity) ok.cast_pos.ne']
    have shift : -log (η : ℝ) ≤ 2 * L := by
      rw [← log_inv]
      refine (log_le_log (inv_pos.2 ok.cast_pos) (by simpa only [one_div] using hη)).trans ?_
      have square : log ((2 * (p : ℝ))^2) = 2 * L := by simp [log_pow, L]
      rw [← square]
      exact log_le_log (by positivity) (by
        have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
        nlinarith [mul_nonneg (sub_nonneg.2 p1) (le_of_lt p0)])
    have nl := log_le_log n0 (show (n : ℝ) ≤ p by exact_mod_cast np)
    have pl : log (p : ℝ) ≤ L := log_le_log p0 (by linarith)
    have bnd : (periodTowerPrimeBound p : ℝ)^2 * log 2 ≤ (b : ℝ)^2 := by
      have h : (periodTowerPrimeBound p : ℝ) ≤ b := by exact_mod_cast b0
      exact (mul_le_mul_of_nonneg_left l2one (by positivity)).trans (by
        simpa only [mul_one] using (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2))
    rw [periodCalibration_log hp hn]
    linarith
  have rank : (δ : ℝ) ≤ (R : ℝ) * b := by exact_mod_cast rd
  have rank2 : (δ : ℝ)^2 ≤ (R : ℝ)^2 * (b : ℝ)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) rank _
  have rank4 : (δ : ℝ)^4 ≤ (R : ℝ)^4 * (b : ℝ)^4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) rank _
  have rankL : (δ : ℝ)^2 * log 2 ≤ (R : ℝ)^2 * S := by
    calc
      _ ≤ ((R:ℝ)^2 * (b:ℝ)^2) * L :=
        mul_le_mul rank2 l2 (log_nonneg (by norm_num)) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have main : (E : ℝ) * log (2 * (N : ℝ) / (η : ℝ)) ≤
      ((Const.CM + 4 : ℝ) * (R : ℝ)^2 * 27 + (Const.CM + 4 : ℝ) * (R : ℝ)^2 * 4) * S := by
    have er : (E : ℝ) ≤ (Const.CM + 4 : ℝ) * ((R:ℝ)^2 * (b:ℝ)^2) := by
      simpa only [E, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using
        mul_le_mul_of_nonneg_left rank2 (show 0 ≤ (Const.CM + 4 : ℝ) by positivity)
    calc
      _ ≤ ((Const.CM + 4 : ℝ) * ((R:ℝ)^2 * (b:ℝ)^2)) * (27*L + 4*(b:ℝ)^2) :=
        mul_le_mul er ratio (log_nonneg base) (by positivity)
      _ = ((Const.CM + 4 : ℝ)*(R:ℝ)^2*27) * ((b:ℝ)^2*L) +
          ((Const.CM + 4 : ℝ)*(R:ℝ)^2*4) * (b:ℝ)^4 := by ring
      _ ≤ ((Const.CM + 4 : ℝ)*(R:ℝ)^2*27) * S +
          ((Const.CM + 4 : ℝ)*(R:ℝ)^2*4) * S :=
        add_le_add (mul_le_mul_of_nonneg_left s2 (by positivity))
          (mul_le_mul_of_nonneg_left s4 (by positivity))
      _ = _ := by ring
  have extra : (G : ℝ) * log 2 ≤ (Const.CD : ℝ) * (R:ℝ)^4 * S := by
    calc
      _ ≤ (G : ℝ) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left l2one (Nat.cast_nonneg G)
      _ ≤ _ := by
        push_cast [G]
        rw [mul_assoc]
        gcongr
        exact rank4.trans (mul_le_mul_of_nonneg_left s4 (by positivity))
  have constant : log 2 ≤ S := l2one.trans S1
  have eqX : log X = (E : ℝ) * log (2 * (N : ℝ) / (η : ℝ)) + (G : ℝ) * log 2 := by
    unfold X
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  rw [eqX]
  push_cast
  change _ ≤ _ * S
  linarith only [rankL, constant, main, extra]

end PrimeFiltration.OneField
