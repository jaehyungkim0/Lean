import SubexponentialFiltration.SeedBudget
import SubexponentialFiltration.Recursion

namespace SubexponentialFiltration

open QL PrimeFiltration RankOne

def blockAmplitude (d k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k+1 < d then 2 * (k+1)^((d-1)/k+1) else d

theorem blockAmplitude_ge (d k : ℕ) (hd : 0 < d) :
    (if 1 ≤ k ∧ k+1 < d then 2 * (√(k+1 : ℕ))^((d-1 : ℝ)/k) else √(d : ℝ)) ≤
      (blockAmplitude d k : ℝ) := by
  rw [blockAmplitude]
  split_ifs with hk
  · push_cast
    have p : (1 : ℝ) ≤ k+1 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    have root : √((k : ℝ)+1) ≤ (k+1 : ℝ) := by
      exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr p) (show (0 : ℝ) ≤ k+1 by positivity)])
    have base : (1 : ℝ) ≤ (√((k : ℝ)+1)) := by
      exact Real.one_le_sqrt.mpr p
    have hdiv : (d-1 : ℝ)/k ≤ (((d-1)/k : ℕ) : ℝ)+1 := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hk.1)).mpr
      have l : d-1 ≤ ((d-1)/k+1)*k := by
        have e := Nat.mod_add_div (d-1) k
        have b := Nat.mod_lt (d-1) hk.1
        rw [Nat.add_mul,one_mul,mul_comm ((d-1)/k) k]
        omega
      have rr : ((d-1 : ℕ) : ℝ) ≤ (((d-1)/k+1 : ℕ) : ℝ)*k := by exact_mod_cast l
      simpa only [Nat.cast_sub hd, Nat.cast_add, Nat.cast_one] using rr
    have up := Real.rpow_le_rpow_of_exponent_le base hdiv
    have ex : (((d-1)/k : ℕ) : ℝ)+1 = (((d-1)/k+1 : ℕ) : ℝ) := by push_cast; rfl
    rw [ex,Real.rpow_natCast] at up
    exact mul_le_mul_of_nonneg_left (up.trans (pow_le_pow_left₀ (by positivity) root _)) (by norm_num)
  · have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    exact (Real.sqrt_le_left (by positivity)).mpr
      (by nlinarith [mul_nonneg (sub_nonneg.mpr d1) (show (0 : ℝ) ≤ d by positivity)])

def seedApproxFactor (n m k : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (max 4 (8 * seedRoundAllowance n m * (2*m*blockAmplitude (2*n) k^2)))

theorem seedApproxFactor_bounds (n m k : ℕ) :
    4 ≤ seedApproxFactor n m k ∧
      8*seedRoundAllowance n m*(2*m*blockAmplitude (2*n) k^2) ≤ seedApproxFactor n m k := by
  have h := Nat.le_pow_clog (show 1 < 2 by decide)
    (max 4 (8 * seedRoundAllowance n m * (2*m*blockAmplitude (2*n) k^2)))
  exact ⟨(le_max_left ..).trans h,(le_max_right ..).trans h⟩

theorem seedSplitDegree_cap {d l q t C : ℝ} {X : ℚ} (hX : 1 ≤ X)
    (degree : d ≤ 0) (total : d = l+q)
    (lineLo : d/2 - Real.log C ≤ l) (lineHi : l ≤ Real.log (X : ℝ)/2)
    (C1 : 1 ≤ C) (cap : C^2 ≤ t) :
    let D := Real.log (X : ℝ)/2+Real.log C
    l ≤ D ∧ q ≤ D ∧ Real.exp (2*D) ≤ (X : ℝ)*t := by
  intro D
  have c : 0 ≤ Real.log C := Real.log_nonneg C1
  have xp : (0 : ℝ) < X := Rat.cast_pos.mpr (zero_lt_one.trans_le hX)
  have x : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  refine ⟨by dsimp [D]; linarith only [lineHi,c],
    by dsimp [D]; linarith only [lineLo,total,degree,x],?_⟩
  rw [show 2*D = Real.log (X : ℝ)+2*Real.log C by dsimp [D]; ring,
    Real.exp_add,Real.exp_log xp,
    show 2*Real.log C = Real.log C+Real.log C by ring,
    Real.exp_add,Real.exp_log (zero_lt_one.trans_le C1),← pow_two]
  exact mul_le_mul_of_nonneg_left cap xp.le

end SubexponentialFiltration
