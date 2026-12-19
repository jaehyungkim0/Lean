import PrimeFiltration.PeriodImprovementLineBounds
import PrimeFiltration.PeriodImprovementSamplerValid
import QL.Num.Logs.Basic

namespace PrimeFiltration.OneField

open QL NumberField

noncomputable def periodImprovementKappa (Θ : ℕ) : ℝ :=
  (Real.log ((Θ : ℝ)^4)-Real.log (3/2))/2

noncomputable def periodImprovementWidth (p n Θ : ℕ) : ℝ :=
  let T := (Θ : ℝ)
  let R := T^11
  1/(Real.sqrt n*R)+34*(p : ℝ)*Real.sqrt n/(Real.sqrt R*T^2)

noncomputable def periodImprovementCountBound (p n Θ : ℕ) : ℝ :=
  1 + 34*(p : ℝ)*(n : ℝ)*(Θ : ℝ)^3*Real.sqrt Θ

section
variable {p n Θ : ℕ}

theorem periodImprovementWidth_pos (hp : 0 < p) (hn : 0 < n) (hΘ : 0 < Θ) :
    0 < periodImprovementWidth p n Θ := by
  unfold periodImprovementWidth
  positivity

theorem periodImprovementKappa_spec (hΘ : 264 ≤ Θ) :
    0 ≤ periodImprovementKappa Θ ∧
      Real.exp (-2*periodImprovementKappa Θ) = (3/2)/(Θ : ℝ)^4 := by
  let T := (Θ : ℝ)
  have large : (264 : ℝ) ≤ T := by dsimp [T]; exact_mod_cast hΘ
  have pos : 0 < T := (by norm_num : (0 : ℝ) < 264).trans_le large
  have scale : (3/2 : ℝ) ≤ T^4 := by
    calc
      _ ≤ 264^4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) large 4
  unfold periodImprovementKappa
  refine ⟨by linarith [Real.log_le_log (by norm_num) scale], ?_⟩
  rw [show -2*((Real.log ((Θ : ℝ)^4)-Real.log (3/2))/2) =
    Real.log (3/2)-Real.log (T^4) by dsimp [T]; ring]
  rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log (pow_pos pos 4)]

theorem periodImprovementWidth_ge (hn : 0 < n) (hΘ : 0 < Θ) :
    1/((n : ℝ)*((Θ : ℝ)^11)^2) +
      (periodShearVariance p n : ℝ)*(periodImprovementLineCorrection Θ : ℝ)/2 ≤
        (periodImprovementWidth p n Θ)^2 := by
  let T := (Θ : ℝ)
  let R := T^11
  let N := (n : ℝ)
  have Npos : 0 < N := Nat.cast_pos.2 hn
  have pos : 0 < T := Nat.cast_pos.2 hΘ
  have rpos : 0 < R := pow_pos pos 11
  let w := 1/(Real.sqrt N*R)
  let z := 34*(p : ℝ)*Real.sqrt N/(Real.sqrt R*T^2)
  have wpos : 0 ≤ w := by dsimp [w]; positivity
  have zpos : 0 ≤ z := by dsimp [z]; positivity
  have ew : w^2 = 1/(N*R^2) := by dsimp [w]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt Npos.le]
  have ez : z^2 = (34 : ℝ)^2*(p : ℝ)^2*N/(R*T^4) := by
    dsimp [z]
    rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt Npos.le, Real.sq_sqrt rpos.le, ← pow_mul]
  have var : (periodShearVariance p n : ℝ)*(periodImprovementLineCorrection Θ : ℝ)/2 =
      1152*(p : ℝ)^2*N/(R*T^4) := by
    unfold periodShearVariance periodImprovementLineCorrection
    push_cast
    change 256*(p : ℝ)^2*N*(9/(R*T^4))/2 = _
    ring
  change _ + _ ≤ (w+z)^2
  rw [var, ← ew]
  have leZ : 1152*(p : ℝ)^2*N/(R*T^4) ≤ z^2 := by
    rw [ez]
    gcongr
    norm_num
  nlinarith only [leZ, mul_nonneg wpos zpos]

theorem periodImprovementWidth_eqBound (hn : 0 < n) (hΘ : 0 < Θ) :
    Real.sqrt n*(Θ : ℝ)^11*periodImprovementWidth p n Θ =
      periodImprovementCountBound p n Θ := by
  let T := (Θ : ℝ)
  let R := T^11
  have np : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have tp : 0 < T := Nat.cast_pos.2 hΘ
  have rp : 0 < R := pow_pos tp 11
  have sr : Real.sqrt R = T^5*Real.sqrt T := by
    rw [show R = (T^5)^2*T by dsimp [R]; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have quotient : R/(Real.sqrt R*T^2) = T^3*Real.sqrt T := by
    apply (div_eq_iff (by positivity)).2
    rw [sr]
    calc
      R = T^10*(Real.sqrt T)^2 := by rw [Real.sq_sqrt tp.le]; dsimp only [R]; ring
      _ = _ := by ring
  unfold periodImprovementWidth periodImprovementCountBound
  change Real.sqrt n*R*(1/(Real.sqrt n*R)+34*(p : ℝ)*Real.sqrt n/(Real.sqrt R*T^2)) =
    1+34*(p : ℝ)*(n : ℝ)*T^3*Real.sqrt T
  rw [mul_add, mul_one_div_cancel (mul_ne_zero (Real.sqrt_pos.2 np).ne' rp.ne')]
  have step : Real.sqrt n*R*(34*(p : ℝ)*Real.sqrt n/(Real.sqrt R*T^2)) =
      34*(p : ℝ)*(n : ℝ)*(R/(Real.sqrt R*T^2)) := by
    calc
      _ = 34*(p : ℝ)*(Real.sqrt n)^2*(R/(Real.sqrt R*T^2)) := by ring
      _ = _ := by rw [Real.sq_sqrt np.le]
  rw [step, quotient]
  ring

end

end PrimeFiltration.OneField
