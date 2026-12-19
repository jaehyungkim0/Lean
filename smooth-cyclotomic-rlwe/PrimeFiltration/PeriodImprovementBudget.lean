import PrimeFiltration.PeriodImprovementCountScales

namespace PrimeFiltration.OneField

open QL Real

/-- A polynomial lower bound on the parameter suffices for both the
exceptional-axis estimate and the complete first-moment budget. -/
theorem periodImprovementBudget_of_large {p n Θ : ℕ} (hp : 0 < p) (hn : 0 < n)
    (large : (32768*(p : ℝ)^2*n)^2 ≤ Θ) :
    264 ≤ Θ ∧ 2048*(p : ℝ)^2*(n : ℝ)^2 ≤ 9*Θ ∧
      34*(p : ℝ)*exp (-2*periodImprovementKappa Θ)*
        periodImprovementCountBound p n Θ ≤ 1/8 := by
  let P : ℝ := p
  let N : ℝ := n
  let T : ℝ := Θ
  let R := √T
  have hp1 : 1 ≤ P := by change (1 : ℝ) ≤ (p : ℝ); exact_mod_cast Nat.succ_le_iff.2 hp
  have hn1 : 1 ≤ N := by change (1 : ℝ) ≤ (n : ℝ); exact_mod_cast Nat.succ_le_iff.2 hn
  have P2 : 1 ≤ P^2 := one_le_pow₀ hp1
  have pn : 1 ≤ P^2*N := one_le_mul_of_one_le_of_one_le P2 hn1
  have hlo : 32768 ≤ 32768*P^2*N := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by norm_num) pn
  have Ts : 32768^2 ≤ T := (pow_le_pow_left₀ (by norm_num) hlo 2).trans large
  have big : 264 ≤ Θ := by
    have h : (264 : ℝ) ≤ Θ := (by norm_num : (264 : ℝ) ≤ 32768^2).trans Ts
    exact_mod_cast h
  have TOne : 1 ≤ T := (by norm_num : (1 : ℝ) ≤ 32768^2).trans Ts
  have Tpos : 0 < T := one_pos.trans_le TOne
  have rOne : 1 ≤ R := (le_sqrt zero_le_one Tpos.le).2 (by simpa using TOne)
  have rPos : 0 < R := one_pos.trans_le rOne
  have sqR : R^2 = T := sq_sqrt Tpos.le
  have rle : 32768*P^2*N ≤ R :=
    (le_sqrt (by positivity) Tpos.le).2 large
  have aBound : 2048*P^2*N^2 ≤ 9*T := by
    have skip : 2048*P^2*N^2 ≤ 32768^2*P^4*N^2 := by
      have pow := mul_le_mul_of_nonneg_left P2 (pow_nonneg (zero_le_one.trans hp1) 2)
      have h : P^2 ≤ P^4 := by nlinarith
      calc
        _ ≤ 32768^2*P^2*N^2 := by gcongr; norm_num
        _ ≤ _ := by gcongr
    refine skip.trans ?_
    calc
      _ = (32768*P^2*N)^2 := by ring
      _ ≤ T := large
      _ ≤ 9*T := by linarith
  refine ⟨big,aBound,?_⟩
  rw [(periodImprovementKappa_spec big).2]
  change 34*P*((3/2)/T^4)*(1+34*P*N*T^3*R) ≤ 1/8
  have dEq : 34*P*((3/2)/T^4)*(1+34*P*N*T^3*R) =
      51*P/T^4 + 1734*P^2*N/R := by
    rw [← sqR]
    field_simp
    ring
  rw [dEq]
  have R_le_T : R ≤ T := by rw [← sqR]; nlinarith
  have R_le_pow : R ≤ T^4 :=
    R_le_T.trans (by simpa using pow_le_pow_right₀ TOne (show 1 ≤ 4 by decide))
  have numer : 51*P + 1734*P^2*N ≤ 1785*P^2*N := by
    have pSmall : P ≤ P^2*N := calc
      _ ≤ P^2 := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hn1
    linarith only [pSmall]
  calc
    _ ≤ 51*P/R + 1734*P^2*N/R := by
      gcongr
    _ = (51*P + 1734*P^2*N)/R := (add_div ..).symm
    _ ≤ (1785*P^2*N)/R := div_le_div_of_nonneg_right numer rPos.le
    _ ≤ 1/8 := by
      rw [div_le_iff₀ rPos]
      apply (show 1785*P^2*N ≤ (1/8:ℝ)*(32768*P^2*N) by
        nlinarith only [show 0 ≤ P^2*N by positivity]).trans
      exact mul_le_mul_of_nonneg_left rle (by norm_num)

end PrimeFiltration.OneField
