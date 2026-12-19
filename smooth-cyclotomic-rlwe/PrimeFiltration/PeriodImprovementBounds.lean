import PrimeFiltration.PeriodQuadricScales

namespace PrimeFiltration.OneField

/-- The scales used for a successful improvement form satisfy the pulled
shear norm bound and the next approximation mass bound. -/
theorem periodImprovementFormBounds {Θ : ℕ} {s a₀ : ℚ} (hs : 0 < s)
    (hΘ : 264 ≤ Θ) (ha₀ : 1 ≤ a₀) (haΘ : a₀ ≤ Θ) :
    let T := (Θ : ℚ)
    let R := T^11
    let lam := periodQuadricLevel Θ s
    let μ := periodQuadricRoot Θ s
    let I := periodQuadricCenterScale Θ s
    let a := 3/2*a₀*T^4
    let b := 3*R*T^2*lam
    0 < T*μ ∧ 0 < 5/4*I ∧ 1 ≤ a ∧
    1/(T^12)^2 ≤ 2/9*(1/R) ∧
    R*(T*μ)^2+(5/4*I)^2/R ≤ b ∧
    4*(3*(T*lam)+3*a*b) ≤ s/T^2 := by
  intro T R lam μ I a b
  have Θpos : 0 < Θ := by omega
  have Tpos : 0 < T := Nat.cast_pos.2 Θpos
  have Tlarge : (264 : ℚ) ≤ T := by dsimp only [T]; exact_mod_cast hΘ
  have Tone : 1 ≤ T := (by norm_num : (1 : ℚ) ≤ 264).trans Tlarge
  have Rpos : 0 < R := pow_pos Tpos 11
  obtain ⟨_, lamPos, Ipos, _, lamBound, _⟩ := periodQuadricScales_spec Θpos hs
  have μpos : 0 < μ := pos_of_mul_pos_right Ipos (pow_nonneg Tpos.le _)
  have aOne : 1 ≤ a := by
    dsimp only [a]
    calc
      (1 : ℚ) ≤ (3/2)*1*1^4 := by norm_num
      _ ≤ _ := by gcongr
  refine ⟨mul_pos Tpos μpos, by positivity, aOne, ?_, ?_, ?_⟩
  · have P : (9/2 : ℚ) ≤ T^13 := by
      calc
        _ ≤ T := (by norm_num : (9/2 : ℚ) ≤ 264).trans Tlarge
        _ = T*1 := (mul_one _).symm
        _ ≤ T*T^12 := mul_le_mul_of_nonneg_left (one_le_pow₀ Tone) Tpos.le
        _ = T^13 := by ring
    have eq : 1/(T^12)^2 = (1/R)/T^13 := by
      dsimp only [R]
      calc
        _ = 1/(T^11*T^13) := by ring_nf
        _ = _ := by field_simp
    rw [eq, div_eq_mul_inv, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have inv : (T^13)⁻¹ ≤ (9/2 : ℚ)⁻¹ := (inv_le_inv₀ (pow_pos Tpos 13) (by norm_num : (0 : ℚ) < 9/2)).2 P
    exact inv.trans_eq (by norm_num)
  · have eq : R*(T*μ)^2+(5/4*I)^2/R = (41/16 : ℚ)*R*T^2*lam := by
      dsimp only [R, I, lam, periodQuadricCenterScale, periodQuadricLevel]
      change T^11*(T*μ)^2+(5/4*(T^12*μ))^2/T^11 = _
      field_simp
      ring
    rw [eq, show b = 3*R*T^2*lam from rfl]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) Rpos.le) (sq_nonneg T)) lamPos.le
  · have lamB : lam ≤ 4*T*(s/T^22) := by
      apply Rat.cast_le (K := ℝ) |>.1
      simpa only [T, lam, periodQuadricMass, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
        Rat.cast_natCast, Rat.cast_pow] using lamBound
    have Ta : T ≤ a₀*T^17 := by
      calc
        _ = 1*(T*1) := by ring
        _ ≤ a₀*(T*T^16) := by gcongr; exact one_le_pow₀ Tone
        _ = _ := by ring
    have factor : 264*a₀ ≤ T^2 := by
      calc
        _ ≤ T*a₀ := mul_le_mul_of_nonneg_right Tlarge (zero_lt_one.trans_le ha₀).le
        _ ≤ T*T := mul_le_mul_of_nonneg_left haΘ Tpos.le
        _ = _ := (pow_two _).symm
    calc
      _ = 12*(T*lam)+54*(a₀*T^17*lam) := by dsimp only [a,b,R]; ring
      _ ≤ 66*(a₀*T^17*lam) := by linarith [mul_le_mul_of_nonneg_right Ta lamPos.le]
      _ ≤ 264*a₀*T^18*s/T^22 := by
        have h := mul_le_mul_of_nonneg_left lamB (show 0 ≤ 66*(a₀*T^17) by positivity)
        convert h using 1 <;> ring
      _ = (264*a₀)*(s/T^4) := by field_simp
      _ ≤ T^2*(s/T^4) := mul_le_mul_of_nonneg_right factor (by positivity)
      _ = _ := by field_simp

end PrimeFiltration.OneField
