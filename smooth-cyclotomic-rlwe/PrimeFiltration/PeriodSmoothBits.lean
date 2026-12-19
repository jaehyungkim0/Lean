import PrimeFiltration.PeriodTowerDyadicCap
import QL.Num.Nat.Size

namespace PrimeFiltration.OneField

open QL Real

/-- A computable integer measure of the same size as the smoothness
parameter. It uses the binary length of the conductor. -/
def periodSmoothBits (p b : ℕ) : ℕ :=
  b^2*(p.size+1)+b^4

theorem periodSmoothBits_poly {Γ : Ctx} {p b : Γ.ι → ℕ} (hp : Poly Γ p) (hb : Poly Γ b) :
    Poly Γ fun i => periodSmoothBits (p i) (b i) :=
  ((hb.nat_pow (Poly.un_const 2)).nat_mul (hp.nat_size.nat_add (Poly.const 1))).nat_add
    (hb.nat_pow (Poly.un_const 4))

theorem periodSmoothSize_le_bits {p b : ℕ} (hp : 0 < p) :
    periodSmoothSize p b ≤ periodSmoothBits p b := by
  have pp : (0:ℝ) < p := Nat.cast_pos.2 hp
  have h : log (2*(p:ℝ)) ≤ p.size+1 := by
    have v : (2*(p:ℝ)) ≤ (2:ℝ)^(p.size+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.lt_size_self p).le) (by norm_num)
    have h := log_le_log (by positivity : (0:ℝ) < 2*(p:ℝ)) v
    rw [log_pow] at h
    have ln : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact h.trans (by push_cast; linarith [mul_le_mul_of_nonneg_left ln (show 0 ≤ (p.size:ℝ)+1 by positivity)])
  unfold periodSmoothSize periodSmoothBits
  push_cast
  gcongr

theorem periodSmoothBits_le_size {p b : ℕ} (hp : 0 < p) :
    (periodSmoothBits p b : ℝ) ≤ 4*periodSmoothSize p b := by
  have two : (1/2:ℝ) ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have logLower : log 2 ≤ log (2*(p:ℝ)) := log_le_log (by norm_num) (by linarith)
  have h : (p.size:ℝ)*log 2 ≤ log (2*(p:ℝ)) := by
    have e := log_le_log (by positivity : (0:ℝ) < (2:ℝ)^p.size)
      (show (2:ℝ)^p.size ≤ 2*(p:ℝ) by exact_mod_cast Nat.two_pow_size_le_two_mul hp)
    rwa [log_pow] at e
  have sz : (p.size:ℝ)+1 ≤ 4*log (2*(p:ℝ)) := by
    nlinarith only [two,logLower,h,mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (α := ℝ) p.size)]
  unfold periodSmoothSize periodSmoothBits
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left sz (show 0 ≤ (b:ℝ)^2 by positivity),show 0 ≤ (b:ℝ)^4 by positivity]

/-- Exponent of the uniform reset cap, formed entirely from integer
input parameters and fixed constants. -/
def periodTowerCapExponent (C a p b : ℕ) : ℕ :=
  (a*(2*C+2)+2)*periodSmoothBits p b

def periodTowerRoomCap (C p b : ℕ) : ℕ :=
  2^(2*C*periodSmoothBits p b)

theorem periodTowerRoomCap_ge {C p b : ℕ} (hp : 0 < p)
    (u : ∀ k (q : PeriodTowerQuery (k+1)), q.1.conductor = p →
      (periodTowerProperRoom q : ℝ) ≤ exp (C*periodSmoothSize p b)) :
    ∀ k (q : PeriodTowerQuery (k+1)), q.1.conductor = p → periodTowerProperRoom q ≤ periodTowerRoomCap C p b := by
  have two : (1/2:ℝ) ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have e : exp ((C:ℝ)*periodSmoothSize p b) ≤ (periodTowerRoomCap C p b : ℝ) := by
    unfold periodTowerRoomCap
    rw [Nat.cast_pow,Nat.cast_ofNat,← exp_log (by norm_num : (0:ℝ) < 2),← exp_nat_mul]
    apply exp_le_exp.mpr
    have hb := mul_le_mul_of_nonneg_left (periodSmoothSize_le_bits (b := b) hp) (Nat.cast_nonneg C)
    have lab := mul_le_mul_of_nonneg_left two (show 0 ≤ (C:ℝ)*(periodSmoothBits p b:ℝ) by positivity)
    push_cast
    nlinarith only [hb,lab]
  exact fun k q eq => Nat.cast_le.1 ((u k q eq).trans e)

theorem periodTowerRoomCap_power_le (C a : ℕ) {p b : ℕ} (b2 : 2 ≤ b) :
    (periodTowerRoomCap C p b + 2)^a ≤ 2^(periodTowerCapExponent C a p b) := by
  let B := periodSmoothBits p b
  have one : 1 ≤ B := by
    unfold B periodSmoothBits
    exact (Nat.pow_pos (by omega : 0 < b)).trans_le (Nat.le_add_left _ _)
  let u := 2*C*B
  have up : 2^u + 2 ≤ 2^(u+2) := by
    rw [pow_add]
    norm_num
    have h : 1 ≤ 2^u := Nat.one_le_two_pow
    omega
  change (2^u+2)^a ≤ _
  refine (Nat.pow_le_pow_left up _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold periodTowerCapExponent u
  change (2*C*B+2)*a ≤ (a*(2*C+2)+2)*B
  nlinarith [Nat.mul_le_mul_left (2*a) one]

end PrimeFiltration.OneField
