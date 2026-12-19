import SubexponentialFiltration.GainSchedule

namespace SubexponentialFiltration

open Real

theorem descentEnvelope_one_le {P c k : ℕ} (hP : 1 ≤ P) :
    (1 : ℝ) ≤ descentEnvelope P c k := by
  have hp : 1 ≤ 2*P*(k+1) := Nat.succ_le_iff.mpr (by have : 0 < P := hP; positivity)
  unfold descentEnvelope
  rw [Nat.cast_pow]
  exact one_le_pow₀ (by exact_mod_cast hp)

theorem gainSchedule_older_le {A P k : ℕ} (hA : 0 < A) (hP : 0 < P) :
    (binarySchedule A (gainRatio P A) k : ℝ) ≤ (3200*(P : ℝ)^5*(A : ℝ)^2)^k := by
  cases k with
  | zero => simp [binarySchedule]
  | succ k =>
    refine (gainSchedule_pointwise hA hP (Nat.succ_pos k)).trans ?_
    have r : 1 ≤ √(2*((k+1 : ℕ) : ℝ)) := Real.one_le_sqrt.mpr (by have h : (0 : ℝ) ≤ k := Nat.cast_nonneg _; push_cast; linarith only [h])
    exact pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) r) _

/-- Ascending forms used in the decreasing sweep have either a small
enough degree to leave a full power of slack, or a large enough degree
to have already gained the uniform factorial improvement. -/
theorem gainDescent_oldCap {A P c J l k : ℕ} (hA : 0 < A) (hP : 1 ≤ P)
    (hJ : 0 < J) (kl : k ≤ l) (lJ : l ≤ J)
    {X Z : ℚ} (hX : 1 ≤ X) (hZ : 1 ≤ Z)
    (Zupper : 3200*(P : ℝ)^5*(A : ℝ)^2/√(J : ℝ) ≤ (Z : ℝ)^2)
    (Zsmall : 3200*(P : ℝ)^5*(A : ℝ)^2 ≤ (Z : ℝ)^4)
    (outside : 2*k ≤ l ∨ J < 2*k) :
    X^(2*k)*binarySchedule A (boundedGainRatio P A J) k ≤ descentTarget P c (2*l) (X*Z) := by
  let C := 3200*(P : ℝ)^5*(A : ℝ)^2
  have x1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have z1 : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
  rw [boundedGainSchedule_eq (kl.trans lJ)]
  have hP' : 0 < P := by omega
  have gain : (binarySchedule A (gainRatio P A) k : ℝ) ≤ (Z : ℝ)^(2*l) := by
    rcases outside with low | high
    · calc
        _ ≤ C^k := gainSchedule_older_le hA hP'
        _ ≤ ((Z : ℝ)^4)^k := pow_le_pow_left₀ (by positivity) Zsmall k
        _ = (Z : ℝ)^(4*k) := (pow_mul _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ z1 (by omega)
    · exact (gainSchedule_upperHalf hA hP' (by omega : 0 < k) (by omega) Zupper hJ).trans
        (pow_le_pow_right₀ z1 (by omega))
  apply (Rat.cast_le (K := ℝ)).mp
  unfold descentTarget
  push_cast
  calc
    _ ≤ (X : ℝ)^(2*l)*(Z : ℝ)^(2*l) := mul_le_mul
      (pow_le_pow_right₀ x1 (by omega)) gain (by
        exact Rat.cast_nonneg.mpr (binarySchedule_pos hA (fun j _ => by
          unfold gainRatio binaryAspectMultiplier
          positivity) k).le) (by positivity)
    _ = ((X : ℝ)*(Z : ℝ))^(2*l) := (mul_pow _ _ _).symm
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (descentEnvelope_one_le hP)

end SubexponentialFiltration
