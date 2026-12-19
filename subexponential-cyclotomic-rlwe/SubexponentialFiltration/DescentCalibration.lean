import SubexponentialFiltration.DeterminantAmplitude
import SubexponentialFiltration.StageCalibration

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField RankOne Real

private theorem rootLog_cap {t : ℕ} (ht : 0 < t) : √(periodRootLog t : ℝ) ≤ 21*(t : ℝ) := by
  have th : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h : (((20*t).log2 : ℕ) : ℝ) ≤ ((20*t : ℕ) : ℝ) := by exact_mod_cast Nat.log2_le_self (20*t)
  have up : (periodRootLog t : ℝ) ≤ 21*(t : ℝ) := by
    unfold periodRootLog
    push_cast at h ⊢
    linarith only [h,th]
  exact (Real.sqrt_le_sqrt up).trans (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))

theorem binarySquareLoss_bound {m n l : ℕ} (hn : 0 < n) :
    periodSquareLoss (n*m) n (l • ω 2 1) ≤
      (2 : ℝ)^18*(n : ℝ)^3*m*((l : ℝ)+1)^18 := by
  let ν := l • ω 2 1
  let L := (l : ℝ)+1
  have cols : ν.cols = l := by
    dsimp [ν]
    rw [cols_smul,cols_ω one_pos one_le_two,mul_one]
  have size : dimV ν = l+1 := by rw [← writtenShapeRank_eq_dimV]; exact binaryShapeRank_row l
  have D : (dimV ν : ℝ) ≤ L := by rw [size]; push_cast; rfl
  have N : (Fintype.card (Path ν ν) : ℝ) ≤ L := by
    exact (show (Fintype.card (Path ν ν) : ℝ) ≤ (dimV ν : ℝ) by exact_mod_cast Path.card_le ν ν).trans D
  have root : (mRoot 2 l : ℝ) ≤ 4*L^8 := by
    unfold mRoot
    push_cast
    have base : 1+2*(l : ℝ) ≤ L^2 := by
      dsimp only [L]
      nlinarith only [sq_nonneg (l : ℝ)]
    calc
      _ ≤ 4*(L^2)^4 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) base _) (by norm_num)
      _ = _ := by rw [← pow_mul]
  have mp : 0 < mRoot 2 l := one_le_mRoot 2 l
  have quad : periodQuadricErrorFactor (n*m) n (mRoot 2 l) ≤
      1344*(n : ℝ)^3*m*L^8 := by
    unfold periodQuadricErrorFactor
    push_cast
    have h := (rootLog_cap (Nat.mul_pos hn mp)).trans (show 21*((n*mRoot 2 l : ℕ) : ℝ) ≤ 21*n*(4*L^8) by
      push_cast
      calc
        _ = (21*(n : ℝ))*(mRoot 2 l : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left root (by positivity))
    calc
      _ ≤ 16*((n : ℝ)*m)*n*(21*n*(4*L^8)) := by gcongr
      _ = _ := by ring
  change periodSquareLoss (n*m) n ν ≤ _
  unfold periodSquareLoss
  rw [cols]
  change 128*(Fintype.card (Path ν ν) : ℝ)*(dimV ν : ℝ)*periodQuadricErrorFactor (n*m) n (mRoot 2 l)*
      (1+(l : ℝ))^8 ≤ _
  calc
    _ ≤ 128*L*L*(1344*(n : ℝ)^3*m*L^8)*L^8 := by
      rw [add_comm 1 (l : ℝ)]
      have qn : 0 ≤ periodQuadricErrorFactor (n*m) n (mRoot 2 l) := by
        unfold periodQuadricErrorFactor
        positivity
      gcongr
    _ = (172032 : ℝ)*((n : ℝ)^3*m*L^18) := by ring
    _ ≤ _ := by
      rw [show (2 : ℝ)^18*(n : ℝ)^3*m*((l : ℝ)+1)^18 = (2 : ℝ)^18*((n : ℝ)^3*m*L^18) by dsimp only [L]; ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

set_option maxHeartbeats 1400000 in
/-- The same stage cap absorbs the logarithmic loss of the square
step, the determinant amplitude, and the margin for the bit reset. -/
theorem binaryDescent_loss {m n l J b : ℕ} (hm : 0 < m) (hn : 0 < n) (hb : 0 < b) :
    Real.log 4 + Real.log ((b : ℝ)^2)/2 +
      Real.log (periodSquareLoss (n*m) n (l • ω 2 1)) ≤
        Real.log (((stageCalibration m n J b : ℝ)*(l+1 : ℕ))^18) := by
  let P := stageCalibration m n J b
  let d := n*m+1
  let c := (200+cLow 2+n*m+3*n+66*((2*J).log2+1))^182+1
  have P_eq : (P : ℝ) = (2 : ℝ)^90*(d : ℝ)^6*(c : ℝ)^2*((b : ℝ)+1) := by
    change (((2 : ℕ)^90*d^6*c^2*(b+1) : ℕ) : ℝ) = _
    push_cast
    norm_num
  have dp : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_pos (n*m))
  have cp : (1 : ℝ) ≤ c := by exact_mod_cast (Nat.succ_pos ((200+cLow 2+n*m+3*n+66*((2*J).log2+1))^182))
  have dn : (n : ℝ) ≤ d := by
    exact_mod_cast (show n ≤ d from (Nat.le_mul_of_pos_right n hm).trans (Nat.le_succ _))
  have dm : (m : ℝ) ≤ d := by
    exact_mod_cast (show m ≤ d from (Nat.le_mul_of_pos_left m hn).trans (Nat.le_succ _))
  have defP : P = stageCalibration m n J b := rfl
  clear_value P d c
  have p1 : (1 : ℝ) ≤ P := by
    rw [P_eq]
    have b1 : (1 : ℝ) ≤ (b : ℝ)+1 := by linarith only [Nat.cast_nonneg (α := ℝ) b]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ dp)) (one_le_pow₀ cp)) b1
  have big : 4*(b : ℝ)*(2 : ℝ)^18*(n : ℝ)^3*m ≤ P := calc
    _ = (2 : ℝ)^20*(n : ℝ)^3*m*b := by ring
    _ ≤ (2 : ℝ)^90*(d : ℝ)^3*d*((b : ℝ)+1) := by
      gcongr
      all_goals norm_num
    _ = (2 : ℝ)^90*(d : ℝ)^4*((b : ℝ)+1) := by ring
    _ ≤ _ := by
      rw [P_eq]
      have d46 : (d : ℝ)^4 ≤ (d : ℝ)^6 := pow_le_pow_right₀ dp (by decide)
      have mm : (2 : ℝ)^90*(d : ℝ)^4 ≤ (2 : ℝ)^90*(d : ℝ)^6*(c : ℝ)^2 :=
        (mul_le_mul_of_nonneg_left d46 (by positivity)).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ cp))
      exact mul_le_mul_of_nonneg_right mm (by positivity)
  let L := (l : ℝ)+1
  let loss := periodSquareLoss (n*m) n (l • ω 2 1)
  have lossPos : 0 < loss := periodSquareLoss_pos (l • ω 2 1) (p := n*m) (n := n) (Nat.mul_pos hn hm) hn
  have bPos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have h : 4*(b : ℝ)*loss ≤ ((P : ℝ)*L)^18 := calc
    _ ≤ 4*(b : ℝ)*((2 : ℝ)^18*(n : ℝ)^3*m*L^18) :=
      mul_le_mul_of_nonneg_left (binarySquareLoss_bound hn) (by positivity)
    _ = (4*(b : ℝ)*(2 : ℝ)^18*(n : ℝ)^3*m)*L^18 := by ring
    _ ≤ (P : ℝ)^18*L^18 := mul_le_mul_of_nonneg_right
      (big.trans (by simpa only [pow_one] using pow_le_pow_right₀ p1 (by decide : 1 ≤ 18))) (by positivity)
    _ = _ := (mul_pow _ _ _).symm
  have logged := Real.log_le_log (mul_pos (mul_pos (by norm_num) bPos) lossPos) h
  rw [Real.log_mul (by positivity) lossPos.ne', Real.log_mul (by norm_num) bPos.ne'] at logged
  rw [← defP]
  change Real.log 4 + Real.log ((b : ℝ)^2)/2+Real.log loss ≤ Real.log (((P : ℝ)*(l+1 : ℕ))^18)
  rw [Real.log_pow (x := (b : ℝ))]
  push_cast
  rw [Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  change Real.log 4 + 2*Real.log (b : ℝ)/2+Real.log loss ≤ _
  rw [Real.log_pow] at logged
  norm_num only [Nat.cast_ofNat] at logged
  change _ ≤ 18*Real.log ((P : ℝ)*L)
  linarith only [logged]

end SubexponentialFiltration
