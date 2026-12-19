import PrimeFiltration.SmoothTotientTopRoom
import PrimeFiltration.PeriodTopQuasi
import PrimeFiltration.PeriodTopFinalBound

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Real OneField
open scoped ENNReal

/-- The dyadic budget parameter for the physical sampler covers both the
top filtration and the call frames of the recursive plane solver. -/
noncomputable def smoothFiltrationBudget {m cap n δ : ℕ} [NeZero m] (a : ℕ)
    (ok : ParOk (primePowerCalibration cap m n, δ, periodExactTolerance n)) : ℕ :=
  2 ^ (max (smoothFiltrationRoom ok) (smoothTowerMachineCap a m cap)).size

theorem smoothFiltrationBudget_bounds {m cap n δ : ℕ} [NeZero m] (a : ℕ)
    (ok : ParOk (primePowerCalibration cap m n, δ, periodExactTolerance n)) (deg : n ≤ m) :
    let W := max (smoothFiltrationRoom ok) (smoothTowerMachineCap a m cap)
    let B := smoothFiltrationBudget a ok
    (W + 1 ≤ B) ∧
    (max (periodSchedulerSamplingRank n δ (setting ok).D) (smoothTowerMachineCap a m cap) ≤ W^2) ∧
    Nat.log 2 m ≤ W.size := by
  intro W B
  have w : W < B := Nat.lt_size_self W
  have mW : m ≤ W := (le_max_left _ _).trans (le_max_left _ _)
  have wp : 0 < W := (NeZero.pos m).trans_le mW
  have roomW : room δ (2*(setting ok).D) ≤ W :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have expLe : δ*(δ-1)/2 ≤ δ^2 :=
    (Nat.div_le_self _ _).trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have vol : (1+2*(setting ok).D)^(δ*(δ-1)/2) ≤ W := by
    refine (Nat.pow_le_pow_right (by positivity) expLe).trans ?_
    exact (Nat.pow_le_pow_left (by omega : 1+2*(setting ok).D ≤ 2*(setting ok).D+2) _).trans roomW
  refine ⟨w, max_le ?_ ((le_max_right _ _).trans (Nat.le_self_pow (by decide) _)), ?_⟩
  · unfold periodSchedulerSamplingRank
    rw [pow_two]
    exact Nat.mul_le_mul (deg.trans mW) vol
  · have powM := Nat.pow_log_le_self 2 (NeZero.ne m)
    exact (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).le_iff_le.mp
      (powM.trans (mW.trans w.le))

theorem smoothFiltration_time_le_quasi {W H j : ℕ} (e : ℕ)
    (hH : H ≤ W) (depth : j ≤ W.size) :
    (↑(periodTowerTime H e j 1 + 1 : ℕ) : ℝ≥0∞) ≤ quasiR (4*(e+3)) (2^W.size) := by
  let s := W.size
  let k := 1+(s+(s*(e+1)+1)*s)
  have h : H ≤ 2^s := hH.trans (Nat.lt_size_self W).le
  have t : periodTowerTime H e j 1 + 1 ≤ 2^k := by
    unfold k
    rw [pow_add 2 1, pow_one]
    simpa only [one_pow, Nat.reduceAdd] using
      (Nat.add_le_add_right (periodTowerTime_mono h (B := 1) le_rfl e j) 1).trans
        (periodTowerTime_quadratic s e j 1 depth)
  have two : (1/2:ℝ) ≤ log 2 := by
    have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at b
    linarith
  have logLe : (k:ℝ) ≤ (((4*(e+3):ℕ):ℝ)) * log (2*(↑(2^s : ℕ):ℝ))^2 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_succ',log_pow]
    dsimp [k]
    push_cast
    have ln : ((s:ℝ)+1)/2 ≤ ((s:ℝ)+1)*log 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left two (show 0 ≤ (s:ℝ)+1 by positivity)]
    have sq := pow_le_pow_left₀ (show (0:ℝ) ≤ ((s:ℝ)+1)/2 by positivity) ln 2
    have mul := mul_le_mul_of_nonneg_left sq (show 0 ≤ 4*((e:ℝ)+3) by positivity)
    have poly : 1+(s:ℝ)+((s:ℝ)*((e:ℝ)+1)+1)*s ≤ 4*((e:ℝ)+3)*(((s:ℝ)+1)/2)^2 := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) e,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (Nat.cast_nonneg (α := ℝ) e)]
    exact (by simpa only [add_assoc] using poly.trans mul)
  rw [quasiR]
  refine (Nat.cast_le.2 t).trans ?_
  rw [← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat, ← rpow_natCast]
  exact ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_le (by norm_num) logLe)

theorem periodSmoothSize_lcm_four {m b : ℕ} (hm : 2 ≤ m) :
    periodSmoothSize (m.lcm 4) b ≤ 2*periodSmoothSize m b := by
  let M := m.lcm 4
  have mp : 0 < m := by omega
  have Mp : 0 < M := Nat.lcm_pos mp (by decide)
  have Mle : M ≤ 4*m := Nat.le_of_dvd (Nat.mul_pos (by decide) mp)
    (Nat.lcm_dvd (dvd_mul_left _ _) (dvd_mul_right _ _))
  have ln : log (2*(M:ℝ)) ≤ 2*log (2*(m:ℝ)) := by
    calc
      _ ≤ log ((2*(m:ℝ))^2) := by
        apply log_le_log (by positivity)
        have h : (M:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast Mle
        have r : (2:ℝ) ≤ m := by exact_mod_cast hm
        nlinarith only [h, mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (sub_nonneg.mpr r)]
      _ = _ := by rw [log_pow]; norm_num
  unfold periodSmoothSize
  nlinarith only [mul_le_mul_of_nonneg_left ln (sq_nonneg (b:ℝ)), show 0 ≤ (b:ℝ)^4 by positivity]

theorem smoothFiltrationBudget_log_le (a R : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {m n δ b cap : ℕ} [NeZero m],
      2 ≤ m → 2 ≤ b → cap ≤ b → n ≤ m → δ ≤ R →
      ∀ (ok : ParOk (primePowerCalibration cap m n, δ, periodExactTolerance n)),
      log (2*(smoothFiltrationBudget a ok : ℝ)) ≤ A*periodSmoothSize m b := by
  obtain ⟨c,top⟩ := smoothFiltrationRoom_bound R
  let C := a*(2*smoothTowerRoomConstant+2)+2
  let A : ℝ := (c:ℝ)+4*C+2
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro m n δ b cap _ hm hb hcap deg rank ok
  let S := periodSmoothSize m b
  let W := max (smoothFiltrationRoom ok) (smoothTowerMachineCap a m cap)
  have hS : 1 ≤ S := periodSmoothSize_one_le (NeZero.pos m) hb
  have castTop : (smoothFiltrationRoom ok : ℝ) ≤ exp ((c:ℝ)*S) := top hm hb hcap deg rank ok
  have exponent : (periodSmoothBits m cap : ℝ) ≤ 4*S := by
    refine (periodSmoothBits_le_size (NeZero.pos m)).trans ?_
    exact mul_le_mul_of_nonneg_left (periodSmoothSize_mono (NeZero.pos m) hcap) (by norm_num)
  have castCap : (smoothTowerMachineCap a m cap : ℝ) ≤ exp (4*C*S) := by
    unfold smoothTowerMachineCap periodTowerCapExponent
    change ((2^(C*periodSmoothBits m cap) : ℕ) : ℝ) ≤ _
    have eq : ((2^(C*periodSmoothBits m cap) : ℕ) : ℝ) =
        exp (((C:ℝ)*(periodSmoothBits m cap:ℝ))*log 2) := by
      rw [← Nat.cast_mul, exp_nat_mul, exp_log (by norm_num), Nat.cast_pow, Nat.cast_ofNat]
    rw [eq]
    apply exp_le_exp.mpr
    have logTwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      (C:ℝ)*(periodSmoothBits m cap:ℝ)*log 2 ≤
          (C:ℝ)*(periodSmoothBits m cap:ℝ) :=
        mul_le_of_le_one_right (show 0 ≤ (C:ℝ)*(periodSmoothBits m cap:ℝ) by positivity) logTwo
      _ ≤ 4*C*S := by nlinarith only [mul_le_mul_of_nonneg_left exponent (Nat.cast_nonneg C)]
  have Wpos : 0 < W := (NeZero.pos m).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have lnW : log (W:ℝ) ≤ ((c:ℝ)+4*C)*S := by
    apply (log_le_iff_le_exp (Nat.cast_pos.2 Wpos)).2
    dsimp only [W]
    rw [Nat.cast_max]
    exact max_le (castTop.trans (exp_le_exp.mpr (by nlinarith only [hS, Nat.cast_nonneg (α := ℝ) C])))
      (castCap.trans (exp_le_exp.mpr (by nlinarith only [hS, Nat.cast_nonneg (α := ℝ) c])))
  have budgetLe : smoothFiltrationBudget a ok ≤ 2*W := Nat.two_pow_size_le_two_mul Wpos
  have lg := log_le_log (by unfold smoothFiltrationBudget; positivity : 0 < 2*(smoothFiltrationBudget a ok : ℝ))
    (show 2*(smoothFiltrationBudget a ok : ℝ) ≤ 2*(2*(W:ℝ)) by exact_mod_cast Nat.mul_le_mul_left 2 budgetLe)
  rw [show log (2*(2*(W:ℝ))) = log 2 + log 2 + log W by
    rw [log_mul (by norm_num) (by positivity), log_mul (by norm_num) (by positivity), add_assoc]] at lg
  have logTwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact lg.trans (by dsimp [A]; nlinarith only [logTwo,lnW,hS])

theorem smoothFiltration_budgetTime_le (c : ℕ × ℕ) (s κ : ℕ) (data : SmoothTotientInput) {A S : ℝ}
    (hS : 1 ≤ S) (logBound : log (2*((2^s : ℕ):ℝ)) ≤ A*S) :
    (budgetTime c (2^s) 1 κ:ℝ) ≤
      exp (((c.1:ℝ)*(2*A+1)^2+64*c.2)*S^2) * (1+κ+bitSize data)^c.2 := by
  have logTwo : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have half : (1/2:ℝ) ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have sz : (s:ℝ)+2 ≤ (2*A+1)*S := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', log_pow, Nat.cast_succ] at logBound
    have t := mul_le_mul_of_nonneg_left half (show 0 ≤ (s:ℝ)+1 by positivity)
    nlinarith only [logBound,t,hS]
  have count : (budget (2^s) 1:ℝ)^c.1 ≤ exp ((c.1:ℝ)*(2*A+1)^2*S^2) := by
    unfold budget
    rw [Nat.log2_two_pow]
    simp only [one_pow,one_mul]
    change ((2^((s+1+1)^2) : ℕ):ℝ)^c.1 ≤ _
    have eq : (((2^((s+1+1)^2) : ℕ):ℝ)^c.1) = exp (↑(((s+1+1)^2)*c.1 : ℕ)*log 2) := by
      rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul,exp_nat_mul,exp_log (by norm_num)]
    rw [eq]
    apply exp_le_exp.mpr
    have sq := pow_le_pow_left₀ (show (0:ℝ) ≤ (s:ℝ)+2 by positivity) sz 2
    refine (mul_le_of_le_one_right (Nat.cast_nonneg _) logTwo).trans ?_
    push_cast
    rw [mul_pow] at sq
    nlinarith only [mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg (α := ℝ) c.1)]
  have κcap : (κ:ℝ)^c.2 ≤ (1+κ+bitSize data)^c.2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by have h : (0:ℝ) ≤ bitSize data := Nat.cast_nonneg _; linarith) _
  have constant : (64:ℝ)^c.2 ≤ exp ((64:ℝ)*c.2*S^2) := by
    have eq : (64:ℝ)^c.2 = exp ((c.2:ℝ)*log 64) := by
      rw [exp_nat_mul,exp_log (by norm_num)]
    rw [eq]
    apply exp_le_exp.mpr
    have log64 : log 64 ≤ 64 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64)]
    have S2 : 1 ≤ S^2 := one_le_pow₀ hS
    nlinarith only [mul_le_mul_of_nonneg_left log64 (Nat.cast_nonneg (α := ℝ) c.2),
      mul_le_mul_of_nonneg_left S2 (show 0 ≤ (64:ℝ)*c.2 by positivity)]
  unfold budgetTime
  push_cast
  rw [mul_pow,← mul_assoc,show ((c.1:ℝ)*(2*A+1)^2+64*c.2)*S^2 =
    (c.1:ℝ)*(2*A+1)^2*S^2 + (64:ℝ)*c.2*S^2 by ring,exp_add]
  exact mul_le_mul (mul_le_mul count constant (by positivity) (by positivity)) κcap (by positivity) (by positivity)

end PrimeFiltration
