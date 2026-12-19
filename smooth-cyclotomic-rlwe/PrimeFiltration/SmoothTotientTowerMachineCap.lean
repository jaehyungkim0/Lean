import PrimeFiltration.SmoothTotientTowerMachineReset
import PrimeFiltration.PeriodSmoothBits

namespace PrimeFiltration

open QL QL.Boot Real OneField

def smoothTowerRoomConstant : ℕ := 4+132*(Const.CM+4)+16*Const.CD

/-- The dyadic room cap used by the executable, computed from the conductor
and the largest prime factor of the input field degree. -/
def smoothTowerMachineCap (a m cap : ℕ) : ℕ :=
  2^(periodTowerCapExponent smoothTowerRoomConstant a m cap)

theorem smoothTowerMachineCap_bounds (a : ℕ) (x : SmoothTowerOrigin) :
    let M := periodTowerRoomCap smoothTowerRoomConstant x.conductor x.cap
    (M+2)^a ≤ smoothTowerMachineCap a x.conductor x.cap ∧
      ∀ j (q : SmoothTowerMachineQuery (j+1)), q.origin = x → q.room ≤ M := by
  intro M
  have b2 := x.cap_two_le
  refine ⟨periodTowerRoomCap_power_le _ _ b2, ?_⟩
  intro j q eq
  have hb := q.origin.cap_two_le
  have upper := q.localRoom_le le_rfl hb
  rw [eq] at upper
  have hC : (smoothTowerRoomConstant : ℝ) = 4+132*(Const.CM+4)+16*Const.CD := by
    unfold smoothTowerRoomConstant
    push_cast
    rfl
  have half : (1/2 : ℝ) ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  suffices e : exp ((smoothTowerRoomConstant : ℝ)*periodSmoothSize x.conductor x.cap) ≤ (M : ℝ) by
    exact Nat.cast_le.1 (upper.trans (hC ▸ e))
  unfold M periodTowerRoomCap
  rw [Nat.cast_pow,Nat.cast_ofNat,← exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul]
  apply exp_le_exp.mpr
  have sm := mul_le_mul_of_nonneg_left (periodSmoothSize_le_bits (b := x.cap) (NeZero.pos x.conductor))
    (Nat.cast_nonneg smoothTowerRoomConstant)
  have log := mul_le_mul_of_nonneg_left half
    (show 0 ≤ (smoothTowerRoomConstant : ℝ)*(periodSmoothBits x.conductor x.cap : ℝ) by positivity)
  push_cast
  nlinarith only [sm,log]

theorem smoothTowerMachineCap_exponent_poly {Γ : Ctx} {m : Γ.ι → ℕ} (a : ℕ)
    (hm : PolyU Γ m) (h₂ : ∀ i, 2 ≤ m i) :
    Poly Γ fun i => periodTowerCapExponent smoothTowerRoomConstant a (m i) (totientPrimeCap (m i)) :=
  (QL.Poly.const ((a*(2*smoothTowerRoomConstant+2)+2) : ℕ)).nat_mul
    (periodSmoothBits_poly hm.toPoly (totientPrimeCap_poly hm h₂).toPoly)

end PrimeFiltration
