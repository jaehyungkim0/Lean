import SubexponentialFiltration.PrimePowerDigits
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq

namespace SubexponentialFiltration

/-- A root lift uses one search through the newly available prime digit.
The positive modulus and exponent are explicit inputs to the written test. -/
def liftRootDigit (p e M a : ℕ) : Option ℕ :=
  (List.range p).find? fun d => (a+d*p^e)^M % p^(e+1) == 1

private theorem power_square_remainder (a b : ℤ) (M : ℕ) :
    ∃ t : ℤ, (a+b)^(M+1) = a^(M+1)+((M+1 : ℕ) : ℤ)*a^M*b+b^2*t := by
  induction M with
  | zero => exact ⟨0,by ring⟩
  | succ M ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨a*t+((M+1 : ℕ) : ℤ)*a^M+b*t,?_⟩
    rw [pow_succ (a+b) (M+1), ht, pow_succ a (M+1)]
    push_cast
    ring

/-- For a simple root modulo a prime, there is precisely one lift digit
to every successive prime power. Divisibility is over integers so the
quotient of the previous error can be used without truncation. -/
theorem rootLiftDigit_existsUnique {p e M a : ℕ} [hp : Fact p.Prime]
    (ep : 1 ≤ e) (hm : 0 < M)
    (root : (p : ℤ)^e ∣ (a : ℤ)^M-1)
    (simple : ((M : ZMod p)*(a : ZMod p)^(M-1)) ≠ 0) :
    ∃! d : ℕ, d < p ∧ (p : ℤ)^(e+1) ∣ ((a : ℤ)+(d : ℤ)*p^e)^M-1 := by
  classical
  obtain ⟨q, hq⟩ := root
  let P := (p : ℤ)^e
  let slope : ℤ := (M : ℤ)*(a : ℤ)^(M-1)
  have pp : 0 < p := hp.out.pos
  have PP : 0 < P := by dsimp [P]; positivity
  have sl : (slope : ZMod p) ≠ 0 := by simpa [slope] using simple
  have rest (d : ℕ) : ∃ r : ℤ, ((a : ℤ)+(d : ℤ)*P)^M-1 = P*(q+d*slope+P*r) := by
    obtain ⟨t, h⟩ := power_square_remainder (a : ℤ) ((d : ℤ)*P) (M-1)
    have eM : M-1+1 = M := by omega
    rw [eM] at h
    refine ⟨(d : ℤ)^2*t,?_⟩
    rw [h]
    change (a : ℤ)^M - 1 = P*q at hq
    dsimp only [slope]
    linear_combination hq
  have criterion (d : ℕ) :
      (p : ℤ)^(e+1) ∣ ((a : ℤ)+(d : ℤ)*p^e)^M-1 ↔
        (q : ZMod p)+(d : ZMod p)*(slope : ZMod p) = 0 := by
    obtain ⟨r, h⟩ := rest d
    have pd : (p : ℤ) ∣ P := by
      obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
      exact ⟨(p : ℤ)^e',by dsimp [P]; rw [he',pow_succ,mul_comm]⟩
    have modP : (P : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr pd
    have cancel (z : ℤ) : P*(p : ℤ) ∣ P*z ↔ (p : ℤ) ∣ z := by
      constructor
      · rintro ⟨t, e⟩
        exact ⟨t, mul_left_cancel₀ PP.ne' (by simpa only [mul_assoc] using e)⟩
      · rintro ⟨t,rfl⟩
        exact ⟨t,(mul_assoc _ _ _).symm⟩
    change (p : ℤ)^(e+1) ∣ ((a : ℤ)+(d : ℤ)*P)^M-1 ↔ _
    rw [h,pow_succ,cancel,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [modP]
  let z : ZMod p := -(q : ZMod p)/(slope : ZMod p)
  have hz : z*(slope : ZMod p) = -(q : ZMod p) := div_mul_cancel₀ _ sl
  refine ⟨z.val,⟨ZMod.val_lt z, (criterion _).mpr ?_⟩,?_⟩
  · rw [ZMod.natCast_zmod_val,hz,add_neg_cancel]
  · intro d hd
    have sol := (criterion d).mp hd.2
    have eq : (d : ZMod p) = z := mul_right_cancel₀ sl ((eq_neg_of_add_eq_zero_right sol).trans hz.symm)
    exact (ZMod.val_natCast_of_lt hd.1).symm.trans (congrArg ZMod.val eq)

/-- The actual finite digit search returns the unique simple-root lift. -/
theorem liftRootDigit_spec {p e M a : ℕ} [hp : Fact p.Prime]
    (ep : 1 ≤ e) (hm : 0 < M)
    (root : (p : ℤ)^e ∣ (a : ℤ)^M-1)
    (simple : ((M : ZMod p)*(a : ZMod p)^(M-1)) ≠ 0) :
    ∃ d, liftRootDigit p e M a = some d ∧ d < p ∧
      (p : ℤ)^(e+1) ∣ ((a : ℤ)+(d : ℤ)*p^e)^M-1 := by
  let pred (d : ℕ) := (a+d*p^e)^M % p^(e+1) == 1
  have pp : 1 < p^(e+1) := one_lt_pow₀ hp.out.one_lt (by omega)
  have isRoot d : pred d = true ↔ (p : ℤ)^(e+1) ∣ ((a : ℤ)+(d : ℤ)*p^e)^M-1 := by
    simp only [pred, beq_iff_eq]
    have eq : ((a+d*p^e)^M % p^(e+1) = 1) ↔ ((a+d*p^e)^M ≡ 1 [MOD p^(e+1)]) := by
      change _ ↔ (_ % _ = 1 % p^(e+1))
      rw [Nat.mod_eq_of_lt pp]
    rw [eq,Nat.ModEq.comm,Nat.modEq_iff_dvd]
    push_cast
    rfl
  obtain ⟨d, h, hUnique⟩ := rootLiftDigit_existsUnique ep hm root simple
  refine ⟨d,?_,h.1,h.2⟩
  change (List.range p).find? pred = some d
  apply List.find?_range_eq_some.mpr
  refine ⟨(isRoot d).mpr h.2,List.mem_range.mpr h.1,?_⟩
  intro i hi
  rw [Bool.not_eq_true']
  cases en : pred i with
  | false => rfl
  | true => exact ((Nat.ne_of_lt hi) (hUnique i ⟨hi.trans h.1,(isRoot i).mp en⟩)).elim

end SubexponentialFiltration
