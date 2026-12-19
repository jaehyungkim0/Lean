import SubexponentialFiltration.BinaryDescent
import SubexponentialFiltration.BinaryNormalize

namespace SubexponentialFiltration

open Real

/-- A polynomial correction stable under each square-root step. -/
def descentEnvelope (P c l : ℕ) : ℕ := (2*P*(l+1))^(4*c)

theorem descentEnvelope_stable {P c l : ℕ} (hP : 1 ≤ P) :
    ((P : ℝ)*(l+1 : ℕ))^c*√(descentEnvelope P c (2*l) : ℝ) ≤ descentEnvelope P c l := by
  let B := (2 : ℝ)*P*((l+1 : ℕ) : ℝ)
  let D := (2 : ℝ)*P*((2*l+1 : ℕ) : ℝ)
  let A := (P : ℝ)*((l+1 : ℕ) : ℝ)
  have pOne : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hi : D ≤ 2*B := by dsimp only [D,B]; push_cast; nlinarith only [pOne]
  have bOne : 2 ≤ B := calc
    (2 : ℝ) = 2*1*1 := by norm_num
    _ ≤ _ := by dsimp only [B]; gcongr; exact_mod_cast Nat.succ_pos l
  have aB : A = B/2 := by dsimp only [A,B]; ring
  have cast (k : ℕ) : (descentEnvelope P c k : ℝ) = ((2 : ℝ)*P*((k+1 : ℕ) : ℝ))^(4*c) := by
    rw [descentEnvelope]
    push_cast
    rfl
  rw [cast,cast]
  change A^c*√(D^(4*c)) ≤ B^(4*c)
  rw [show 4*c = (2*c)*2 by omega, pow_mul D, Real.sqrt_sq (by positivity)]
  have better : A*D^2 ≤ B^4 := by
    rw [aB]
    calc
      _ ≤ (B/2)*(2*B)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi _) (by positivity)
      _ = 2*B^3 := by ring
      _ ≤ _ := by
        have le := mul_le_mul_of_nonneg_right bOne (show 0 ≤ B^3 by positivity)
        linarith only [le]
  rw [pow_mul D, ← mul_pow, show 2*c*2 = 4*c by omega]
  simpa only [pow_mul B] using pow_le_pow_left₀ (show 0 ≤ A*D^2 by positivity) better c

/-- Descending powers can use any child upper bound in the form
(Z^{2l}F(2l)), including the older, low-degree ascending powers. -/
theorem descent_scale_with_envelope {Z : ℝ} {P c l : ℕ} (hP : 1 ≤ P)
    {H loss : ℝ} (hloss : loss ≤ Real.log (((P : ℝ)*(l+1 : ℕ))^c))
    (hH : H ≤ (2*l : ℕ)*Real.log Z+Real.log (descentEnvelope P c (2*l) : ℝ)) :
    H/2+loss ≤ (l : ℝ)*Real.log Z+Real.log (descentEnvelope P c l : ℝ) := by
  have p : (0 : ℝ) < ((P : ℝ)*(l+1 : ℕ))^c :=
    pow_pos (mul_pos (Nat.cast_pos.mpr hP) (Nat.cast_pos.mpr (Nat.succ_pos l))) _
  have d (k : ℕ) : (0 : ℝ) < descentEnvelope P c k := by
    unfold descentEnvelope
    have : 0 < P := by omega
    positivity
  have stable := Real.log_le_log (mul_pos p (Real.sqrt_pos.2 (d _))) (descentEnvelope_stable (c := c) (l := l) hP)
  rw [Real.log_mul p.ne' (Real.sqrt_pos.2 (d _)).ne',Real.log_sqrt (d _).le] at stable
  push_cast at hH
  linarith only [hH,hloss,stable]

end SubexponentialFiltration
