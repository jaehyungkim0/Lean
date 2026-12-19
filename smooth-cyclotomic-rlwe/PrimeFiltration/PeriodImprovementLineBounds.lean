import PrimeFiltration.PeriodImprovementBounds

namespace PrimeFiltration.OneField

open QL

def periodImprovementLineCorrection (Θ : ℕ) : ℚ := 9/((Θ : ℚ)^11*(Θ : ℚ)^4)

theorem periodImprovementLineBounds {Θ : ℕ} {s : ℚ}
    (hΘ : 0 < Θ) (hs : 0 < s) :
    let T := (Θ : ℚ)
    let R := T^11
    let d := periodImprovementLineCorrection Θ
    let I := periodQuadricCenterScale Θ s
    let b := 3*R*T^2*periodQuadricLevel Θ s
    let a := d*I^2/2
    0 < d ∧ 1/(T^12)^2 ≤ d ∧ 0 < a ∧ 0 < b ∧
      a = b*(3/2)/T^4 ∧ periodQuadricMass Θ s ≤ a := by
  intro T R d I b a
  have Tpos : 0 < T := Nat.cast_pos.2 hΘ
  have Tone : 1 ≤ T := by dsimp only [T]; exact_mod_cast (Nat.succ_le_iff.2 hΘ)
  obtain ⟨mass,lamPos,Ipos,lamLower,_,_⟩ := periodQuadricScales_spec hΘ hs
  have dpos : 0 < d := by dsimp [d, periodImprovementLineCorrection]; positivity
  have apos : 0 < a := by dsimp [a]; positivity
  have bpos : 0 < b := by dsimp [b]; positivity
  have aEq : a = b*(3/2)/T^4 := by
    dsimp only [a, b, d, I, R, periodImprovementLineCorrection, periodQuadricCenterScale, periodQuadricLevel]
    change (9/(T^11*T^4))*(T^12*periodQuadricRoot Θ s)^2/2 = _
    field_simp
    ring
  refine ⟨dpos, ?_, apos, bpos, aEq, ?_⟩
  · have pow1 : 1 ≤ T^9 := one_le_pow₀ Tone
    have base : T^15 ≤ T^24 := by
      calc
        _ = T^15*1 := (mul_one _).symm
        _ ≤ T^15*T^9 := mul_le_mul_of_nonneg_left pow1 (by positivity)
        _ = _ := by ring
    calc
      _ = (T^24)⁻¹ := by rw [one_div, ← pow_mul]
      _ ≤ (T^15)⁻¹ := (inv_le_inv₀ (pow_pos Tpos _) (pow_pos Tpos _)).2 base
      _ ≤ 9*(T^15)⁻¹ := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = d := by dsimp only [d, periodImprovementLineCorrection]; change _ = 9/(T^11*T^4); ring_nf
  · have lam : T*periodQuadricMass Θ s ≤ periodQuadricLevel Θ s := by
      exact Rat.cast_le (K := ℝ) |>.1 (by simpa only [T, Rat.cast_mul, Rat.cast_natCast] using lamLower)
    have m_le : periodQuadricMass Θ s ≤ T*periodQuadricMass Θ s :=
      le_mul_of_one_le_left mass.le Tone
    have ea : a = (9/2 : ℚ)*T^9*periodQuadricLevel Θ s := by
      rw [aEq]
      dsimp only [b, R]
      field_simp
      ring
    rw [ea]
    refine (m_le.trans lam).trans (le_mul_of_one_le_left lamPos.le ?_)
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ Tone)

end PrimeFiltration.OneField
