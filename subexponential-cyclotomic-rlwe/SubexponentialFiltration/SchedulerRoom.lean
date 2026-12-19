import SubexponentialFiltration.SchedulerCalibration
import PrimeFiltration.SmoothTotientTopRoom

namespace SubexponentialFiltration

open QL QL.P01 QL.Approx QL.Boot Real PrimeFiltration OneField

theorem schedulerRoom_polynomial (e R : ℕ) :
    ∃ C d : ℕ, ∀ {m n δ : ℕ} [NeZero m], 2 ≤ m → n ≤ m → δ ≤ R →
      ∀ (ok : ParOk (primePowerCalibration (schedulerCap e m) m n, δ, periodExactTolerance n)),
      smoothFiltrationRoom ok ≤ C * m^d := by
  obtain ⟨E,split⟩ := cyclotomic_splitPrime_polynomial
  let B := (Const.CM+4)*R^2
  let a := R^2+39*B+Const.CD*R^4
  let b := 16*(e+1)*B
  let C := 2^a*4^b
  let d := max 1 (max (E*R^2) (b+6*B))
  refine ⟨C,d,?_⟩
  intro m n δ _ hm hn hr ok
  let l := Nat.clog 2 (2*m)
  have lpos : l ≠ 0 := by
    have h := Nat.le_pow_clog (show 1 < 2 by decide) (2*m)
    change 2*m ≤ 2^l at h
    intro e
    rw [e,pow_zero] at h
    omega
  have P : (2 : ℕ)^l ≤ 4*m := by
    have h := Nat.pow_pred_clog_lt_self (show 1 < 2 by decide) (show 1 < 2*m by omega)
    change (2 : ℕ)^(l-1) < 2*m at h
    rw [show l = (l-1)+1 by omega,pow_succ]
    omega
  have cap := (schedulerCap_square_bounds e m).2
  change (schedulerCap e m)^2 ≤ 4*((e+1)*l+1) at cap
  have cap4 : 4*(schedulerCap e m)^2 ≤ 16+16*((e+1)*l) := by omega
  have eta : (1 : ℝ) / (periodExactTolerance n : ℝ) ≤ 4*m := by
    unfold periodExactTolerance
    push_cast
    by_cases h : n = 0
    · simp [h]
    · rw [one_div_div,div_one]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num)
  have estimate := primePowerTowerRoom_le (R := R) hn hr ok eta
  have exp : R^2+(23+4*(schedulerCap e m)^2)*B+Const.CD*R^4 ≤ a+l*b := by
    have bound : (23+4*(schedulerCap e m)^2)*B ≤ (39+16*(e+1)*l)*B :=
      Nat.mul_le_mul_right B (by rw [Nat.mul_assoc]; omega)
    have eq : (39+16*(e+1)*l)*B = 39*B+l*b := by dsimp [b]; ring
    dsimp only [a]
    omega
  have bound : room δ (2*(setting ok).D) ≤ C*m^(b+6*B) := by
    refine estimate.trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) exp)).trans ?_)
    rw [pow_add,pow_mul]
    calc
      _ ≤ (2^a*(4*m)^b)*m^(6*B) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left P _))
      _ = _ := by dsimp [C]; rw [mul_pow,pow_add]; ring
  have hC : 0 < C := by dsimp [C]; positivity
  have hD j (hj : j ≤ d) : m^j ≤ C*m^d :=
    (Nat.pow_le_pow_right (by omega) hj).trans (Nat.le_mul_of_pos_left _ hC)
  have splitCap : (leastCyclotomicSplitPrime m)^(δ*δ) ≤ m^(E*R^2) := by
    refine (Nat.pow_le_pow_left (split m hm) _).trans ?_
    rw [← pow_mul,pow_two R]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left E (Nat.mul_le_mul hr hr))
  unfold smoothFiltrationRoom
  apply max_le ((pow_one m).symm.le.trans (hD 1 (le_max_left _ _)))
  apply max_le (splitCap.trans (hD _ ((le_max_left _ _).trans (le_max_right _ _))))
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
    ((le_max_right _ _).trans (le_max_right _ _))))

end SubexponentialFiltration
