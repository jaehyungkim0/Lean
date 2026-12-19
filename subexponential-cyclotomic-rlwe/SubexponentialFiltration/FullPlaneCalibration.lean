import SubexponentialFiltration.SchedulerPlane
import SubexponentialFiltration.ScheduledPlane
import SubexponentialFiltration.Ambient

namespace SubexponentialFiltration

open QL QL.P01 QL.Boot PrimeFiltration

noncomputable def fullPlaneExponent : ℕ := 16*weakGainExponent+2

theorem fullPlaneQuality_le {N n m k : ℕ} (hN : 2 ≤ N) (hn : N ≤ m) :
    4*scheduledPlaneFactor N n m k ≤ m^fullPlaneExponent := by
  have mTwo : 2 ≤ m := hN.trans hn
  let l := Nat.clog 2 (2*N)
  have pos : 0 < l := by
    have cap := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2*N)
    by_contra! small
    have z : l = 0 := by omega
    change 2*N ≤ 2^l at cap
    rw [z,pow_zero] at cap
    omega
  have step := Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) (by omega : 1 < 2*N)
  have limit : gainDyadicBase N ≤ 4*N := by
    change 2^l ≤ 4*N
    change (2 : ℕ)^(l-1) < 2*N at step
    rw [show l = (l-1)+1 by omega,pow_succ]
    omega
  have base : gainDyadicBase N ≤ m^4 := by
    have m2 : 4 ≤ m^2 := Nat.pow_le_pow_left mTwo 2
    calc
      _ ≤ 4*N := limit
      _ ≤ 4*m := Nat.mul_le_mul_left _ hn
      _ ≤ m^2*m^2 := Nat.mul_le_mul m2 (by nlinarith only [mTwo])
      _ = _ := by ring
  calc
    _ ≤ 4*(gainDyadicBase N^weakGainExponent)^4 :=
      Nat.mul_le_mul_left _ (scheduledPlaneFactor_bound hN)
    _ ≤ m^2*((m^4)^weakGainExponent)^4 := Nat.mul_le_mul (Nat.pow_le_pow_left mTwo 2)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left base _) _)
    _ = _ := by unfold fullPlaneExponent; rw [← pow_mul,← pow_mul,← pow_add]; congr 1; ring

theorem fullPlaneQuality_le_scheduler {N n m k : ℕ} (hN : 2 ≤ N) (hn : N ≤ m) :
    4*scheduledPlaneFactor N n m k ≤ primePowerTowerQuality m (schedulerCap fullPlaneExponent m) :=
  (fullPlaneQuality_le hN hn).trans (schedulerCallQuality_ge fullPlaneExponent m (by omega))

end SubexponentialFiltration
