import SubexponentialFiltration.BinaryCalibration
import SubexponentialFiltration.BinaryProducts
import PrimeFiltration.PeriodSchedulerBudgets
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent PrimeFiltration OneField Real

/-- The largest component dimensions needed in a binary stage, including
all determinant twists. -/
theorem binaryShapeRank_twist (a b : ℕ) : writtenShapeRank (a • ω 2 1+b • ω 2 2) = a+1 := by
  rw [writtenShapeRank_eq_dimV]
  let ν := a • ω 2 1+b • ω 2 2
  have h : dimV ν + ν 1 = ν 0 + 1 := by
    have formula := dimV_eq_prod ν
    have e : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have e' : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    simp only [Fin.prod_univ_two,e,e',Finset.prod_singleton,Finset.prod_empty,Shape.dd] at formula
    exact_mod_cast show (dimV ν : ℚ)+ν 1 = ν 0+1 by simp [formula]; ring
  change dimV (a • ω 2 1+b • ω 2 2) + (a • ω 2 1+b • ω 2 2) 1 =
    (a • ω 2 1+b • ω 2 2) 0 + 1 at h
  have h₀ : (a • ω 2 1+b • ω 2 2) 0 = a+b := by simp [ω_apply]
  have h₁ : (a • ω 2 1+b • ω 2 2) 1 = b := by simp [ω_apply]
  omega

theorem binaryShapeRank_row (a : ℕ) : writtenShapeRank (a • ω 2 1) = a+1 := by
  simpa using binaryShapeRank_twist a 0

theorem binaryAscent_rankBound {j : ℕ} (a : Alpha binaryInterior (2*j)) :
    writtenShapeRank a.nu ≤ 4*j+1 := by
  rw [binaryAscendShape,binaryShapeRank_twist]
  omega

/-- Quadric tolerance polynomial for one tensor stage. -/
def stageQuadricCalibration (m n j : ℕ) : ℕ :=
  binaryCalibration (n*m) n j (2*j+1)

/-- A single cap for all stages, with logarithmic dependence on the largest
tensor degree. The parameter `b` bounds the determinant amplitude. -/
def stageCalibration (m n J b : ℕ) : ℕ :=
  let Δ := 200+cLow 2+n*m+3*n+66*((2*J).log2+1)
  (2:ℕ)^90*(n*m+1)^6*(Δ^182+1)^2*(b+1)

/-- The independent dyadic cutoff is polynomial in the field data and
has no dependence on the aspect ratio or the input metric. -/
def stageChildCutoff (m n : ℕ) : ℕ := 2^(Nat.clog 2 (4096*n*m))

theorem stageChildCutoff_spec {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    let X := stageChildCutoff m n
    IsPow2 (X : ℚ) ∧ 1 ≤ X ∧ 4096*n*m ≤ X ∧ X ≤ 8192*n*m := by
  intro X
  let d := 4096*n*m
  let f := Nat.clog 2 d
  have hlo : d ≤ X := Nat.le_pow_clog (by decide) d
  have h1 : 1 < d := by dsimp [d]; calc
    1 < 4096 := by decide
    _ ≤ 4096*n*m := (Nat.le_mul_of_pos_right 4096 hn).trans (Nat.le_mul_of_pos_right _ hm)
  have place : 1 ≤ f := by
    by_contra! no
    have z : f = 0 := by omega
    change d ≤ 2^f at hlo
    rw [z,pow_zero] at hlo
    omega
  have hi := Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) h1
  have double : X = 2^f := rfl
  refine ⟨⟨(f : ℤ), by simp [double]⟩, Nat.one_le_two_pow, hlo, ?_⟩
  rw [double,← Nat.sub_add_cancel place,pow_succ]
  change 2^(f-1) < d at hi
  have eq : 8192*n*m = 2*d := by dsimp [d]; ring
  omega

private theorem log_le_size (n : ℕ) : Real.log n ≤ (n.log2 : ℝ)+1 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := (Real.log2_bounds (n+1)).2
    rw [Real.logb,div_lt_iff₀ (Real.log_pos one_lt_two)] at h
    exact h.le.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))

theorem stageQuadric_uniform {m n j J : ℕ} (hn : 0 < n) (hj : 1 ≤ j) (hJ : j ≤ J) :
    let Δ := 200+cLow 2+n*m+3*n+66*((2*J).log2+1)
    stageQuadricCalibration m n j ≤ Δ^182 := by
  intro Δ
  have h := binaryCalibrationBase_le (n*m) n j (2*j+1) hn hj (by omega) (by omega)
  have logN := Real.log_le_self (show (0 : ℝ) ≤ n by positivity)
  have logJ := (Real.log_le_log (show 0 < 2*(j : ℝ) by positivity)
    (show 2*(j : ℝ) ≤ (2*J : ℕ) by exact_mod_cast Nat.mul_le_mul_left 2 hJ)).trans (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using log_le_size (2*J))
  have le : (binaryCalibrationBase (n*m) n j (2*j+1) : ℝ) ≤ Δ := by
    dsimp [Δ]
    push_cast at *
    linarith only [h,logN,logJ]
  exact Nat.pow_le_pow_left (by exact_mod_cast le) _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem stageCalibration_bounds {m n j J b : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hj : 1 ≤ j) (hJ : j ≤ J) :
    let P := stageCalibration m n J b
    let Θ := stageQuadricCalibration m n j
    let X := stageChildCutoff m n
    2 ≤ P ∧ Θ ≤ P ∧ X ≤ P ∧
    (512*((n*m^2 : ℕ) : ℝ)*(n : ℝ)^2*((Θ : ℝ)+1) ≤ P) ∧
    ((Θ : ℝ)*(4608*Real.exp 3*(800*(n : ℝ))^5)*b ≤ P) := by
  intro P Θ X
  let Δ := 200+cLow 2+n*m+3*n+66*((2*J).log2+1)
  let c := Δ^182+1
  let d := n*m+1
  have eq : (P : ℝ) = (2:ℝ)^90*(d : ℝ)^6*(c : ℝ)^2*((b : ℝ)+1) := by
    change (((2:ℕ)^90*d^6*c^2*(b+1) : ℕ) : ℝ) = _
    push_cast
    norm_num
  have t : Θ ≤ c := (stageQuadric_uniform (m := m) hn hj hJ).trans (Nat.le_succ _)
  have t' : (Θ : ℝ)+1 ≤ (c : ℝ) := by exact_mod_cast Nat.succ_le_succ (stageQuadric_uniform (m := m) hn hj hJ)
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by dsimp [d]; omega)
  have c1 : (1 : ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by dsimp [c]; omega)
  have nle : (n : ℝ) ≤ d := by
    exact_mod_cast (show n ≤ d from (Nat.le_mul_of_pos_right n hm).trans (Nat.le_succ _))
  have mle : (m : ℝ) ≤ d := by
    exact_mod_cast (show m ≤ d from (Nat.le_mul_of_pos_left m hn).trans (Nat.le_succ _))
  have leX : X ≤ 8192*n*m := (stageChildCutoff_spec hm hn).2.2.2
  have dEq : d = n*m+1 := rfl
  clear_value P Θ c d X
  have base : (2:ℝ)^90*(d : ℝ)^6*(c : ℝ)^2 ≤ P :=
    eq.symm ▸ le_mul_of_one_le_right
      (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2^90) (pow_nonneg (Nat.cast_nonneg d) 6))
        (sq_nonneg (c : ℝ)))
      (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) b))
  have weak : (2:ℝ)^90*d ≤ P := by
    refine le_trans ?_ base
    calc
      _ ≤ (2:ℝ)^90*(d : ℝ)^6 := by gcongr; exact (pow_one (d : ℝ)).symm.trans_le (pow_le_pow_right₀ d1 (by decide))
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ c1)
  have P2 : (2 : ℝ) ≤ P := ((show (2 : ℝ) ≤ (2:ℝ)^90 by norm_num).trans
    (le_mul_of_one_le_right (by positivity) d1)).trans weak
  have powD : (d : ℝ)^5 ≤ (d : ℝ)^6 := pow_le_pow_right₀ d1 (by decide : 5 ≤ 6)
  have powC : (c : ℝ) ≤ (c : ℝ)^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ c1 (by decide : 1 ≤ 2)
  have Pc : (c : ℝ) ≤ P := by
    calc
      _ ≤ (c : ℝ)^2 := by simpa only [pow_one] using pow_le_pow_right₀ c1 (by decide : 1 ≤ 2)
      _ ≤ _ := (le_mul_of_one_le_left (by positivity)
        (one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 2^90) (one_le_pow₀ d1))).trans base
  have cutoff : (X : ℝ) ≤ P := calc
    _ ≤ ((8192*n*m : ℕ) : ℝ) := by exact_mod_cast leX
    _ ≤ (2 : ℝ)^90*d := by
      rw [dEq]
      push_cast
      have q : (0 : ℝ) ≤ n*m := by positivity
      linarith only [q]
    _ ≤ _ := weak
  have wide : 512*((n*m^2 : ℕ) : ℝ)*(n : ℝ)^2*((Θ : ℝ)+1) ≤ P := by
    push_cast
    calc
      _ ≤ 512*((d : ℝ)*(d : ℝ)^2)*(d : ℝ)^2*(c : ℝ) := by gcongr
      _ = 512*(d : ℝ)^5*c := by ring
      _ ≤ (2:ℝ)^90*(d : ℝ)^6*(c : ℝ)^2 := by
        gcongr
        all_goals first | exact powD | exact powC | norm_num
      _ ≤ _ := base
  have e3 : Real.exp 3 ≤ 27 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have shape : (Θ : ℝ)*(4608*Real.exp 3*(800*(n : ℝ))^5)*b ≤ P := by
    rw [eq]
    calc
      _ ≤ (c : ℝ)*(4608*27*(800*(d : ℝ))^5)*((b : ℝ)+1) := by
        have tReal : (Θ : ℝ) ≤ c := by exact_mod_cast t
        have bReal : (b : ℝ) ≤ (b : ℝ)+1 := by linarith
        gcongr
      _ = (4608*27*800^5)*(d : ℝ)^5*c*((b : ℝ)+1) := by ring
      _ ≤ _ := by
        gcongr
        all_goals first | exact powD | exact powC | norm_num
  exact ⟨by exact_mod_cast P2, by exact_mod_cast ((show (Θ : ℝ) ≤ c by exact_mod_cast t).trans Pc),
    by exact_mod_cast cutoff, wide, shape⟩

end SubexponentialFiltration
