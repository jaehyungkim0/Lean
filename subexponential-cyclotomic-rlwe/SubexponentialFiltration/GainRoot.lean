import SubexponentialFiltration.GainDescentCap

namespace SubexponentialFiltration

open QL PrimeFiltration OneField RankOne Real

/-- The fourth root of (2J) is an integer in the dyadic schedule. A
rational upper square root of this quotient suffices for the descent. -/
def gainRoot (P A R : ℕ) : ℚ :=
  rootAbove (6400*(P : ℚ)^5*(A : ℚ)^2/(R : ℚ)^2) 2 1

theorem gainRoot_spec {P A R J : ℕ} (hP : 1 ≤ P) (hR : 1 ≤ R)
    (dim : R^4 = 2*J) (large : R^4 ≤ A) :
    let Z := gainRoot P A R
    1 ≤ Z ∧
    3200*(P : ℝ)^5*(A : ℝ)^2/√(J : ℝ) ≤ (Z : ℝ)^2 ∧
    3200*(P : ℝ)^5*(A : ℝ)^2 ≤ (Z : ℝ)^4 ∧
    (Z : ℝ) ≤ 160*(P : ℝ)^3*A/R := by
  intro Z
  let Q := 6400*(P : ℚ)^5*(A : ℚ)^2/(R : ℚ)^2
  let q := (Q : ℝ)
  let t := √q
  have p : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have r : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have Rpos : (0 : ℝ) < R := zero_lt_one.trans_le r
  have Apow : (R : ℝ)^4 ≤ A := by exact_mod_cast large
  have rtwo : (R : ℝ)^2 ≤ A := (pow_le_pow_right₀ r (by decide : 2 ≤ 4)).trans Apow
  have aOne : (1 : ℝ) ≤ A := (one_le_pow₀ r).trans rtwo
  have pPow : (1 : ℝ) ≤ (P : ℝ)^5 := one_le_pow₀ p
  have Jpos : 0 < J := by
    have hp4 : 0 < R^4 := pow_pos hR _
    omega
  have qeq : q = 6400*(P : ℝ)^5*(A : ℝ)^2/(R : ℝ)^2 := by dsimp [q,Q]; push_cast; rfl
  have qpos : 0 < q := by rw [qeq]; positivity
  have tp : 0 < t := Real.sqrt_pos.2 qpos
  have sq : t^2 = q := Real.sq_sqrt qpos.le
  obtain ⟨lower,upper⟩ := rootAbove_spec tp (a := 2) (p := 1) (by decide) (by decide) sq
  change t < (Z : ℝ) at lower
  have zhi : (Z : ℝ) ≤ 2*t := by simpa only [Z,gainRoot,Q,Nat.cast_one,div_one,one_add_one_eq_two] using upper
  have tlo : (A : ℝ) ≤ q := by
    rw [qeq,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (A : ℝ)*(A : ℝ) := mul_le_mul_of_nonneg_left rtwo (by positivity)
      _ = (A : ℝ)^2 := by ring
      _ ≤ _ := by
        refine le_mul_of_one_le_left (by positivity) ?_
        linarith only [pPow]
  have zsq : q ≤ (Z : ℝ)^2 := sq ▸ pow_le_pow_left₀ tp.le lower.le _
  have zone : (1 : ℝ) ≤ Z := (Real.one_le_sqrt.mpr (aOne.trans tlo)).trans lower.le
  refine ⟨by exact_mod_cast zone, ?_, ?_, ?_⟩
  · refine le_trans ?_ zsq
    rw [qeq]
    have Jroot : (R : ℝ)^2 ≤ 2*√(J : ℝ) := by
      have h : (R : ℝ)^4 = 2*(J : ℝ) := by exact_mod_cast dim
      have rSq : √(2*(J : ℝ)) = (R : ℝ)^2 := by rw [← h,show 4 = 2*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
      have aux : √(2*(J : ℝ)) ≤ 2*√(J : ℝ) := by
        apply (Real.sqrt_le_iff).2
        refine ⟨by positivity,?_⟩
        rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg J)]
        nlinarith only [Nat.cast_nonneg (α := ℝ) J]
      exact rSq ▸ aux
    calc
      _ = (6400*(P : ℝ)^5*(A : ℝ)^2)/(2*√(J : ℝ)) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) Jroot
  · have strong : 3200*(P : ℝ)^5*(A : ℝ)^2 ≤ q*q := by
      calc
        _ ≤ (6400*(P : ℝ)^5*(A : ℝ)^2) := by
          nlinarith only [show 0 ≤ (P : ℝ)^5*(A : ℝ)^2 by positivity]
        _ = q*(R : ℝ)^2 := by rw [qeq]; field_simp
        _ ≤ q*q := mul_le_mul_of_nonneg_left (rtwo.trans tlo) qpos.le
    refine strong.trans ?_
    rw [show 4 = 2*2 by decide,pow_mul,pow_two]
    exact mul_le_mul zsq zsq qpos.le (sq_nonneg _)
  · refine zhi.trans ?_
    rw [show 160*(P : ℝ)^3*A/R = 2*(80*(P : ℝ)^3*A/R) by ring]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    rw [qeq,div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have pp : (P : ℝ)^5 ≤ (P : ℝ)^6 := pow_le_pow_right₀ p (by decide)
    rw [show (80*(P : ℝ)^3*A)^2 = 6400*(P : ℝ)^6*(A : ℝ)^2 by ring]
    gcongr

end SubexponentialFiltration
