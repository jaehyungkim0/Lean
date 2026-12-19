import SubexponentialFiltration.ScheduledPlane
import SubexponentialFiltration.ValueGrowth

namespace SubexponentialFiltration

open QL PrimeFiltration OneField Real

def valueSwitchIndex (N d : ℕ) := gainDyadicBase N^(2*d)
def valueLastIndex (N d : ℕ) := gainDyadicBase N^(4*d)

private theorem four_pow_ge_twice_sq (j : ℕ) (hj : 1 ≤ j) : 2*j^2 ≤ 4^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hz : j = 0
    · simp [hz]
    · have s : j+1 ≤ 2*j := by omega
      calc
        _ ≤ 2*(2*j)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s 2)
        _ = 4*(2*j^2) := by ring
        _ ≤ 4*4^j := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := (pow_succ' ..).symm

/-- A fixed polynomial degree suffices for every value probe whose
starting approximation is bounded by the promised-plane schedule. -/
theorem uniformValue_parameters :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ {N n m A : ℕ}, 2 ≤ N → 1 ≤ n → n ≤ N → 0 < m → m ≤ 2*N^2 →
      1 ≤ A → A ≤ (gainDyadicBase N^weakGainExponent)^4 →
      let j₀ := valueSwitchIndex N d
      let J := valueLastIndex N d
      let P := stageCalibration m n J (determinantAmplitude n m)
      let r := valueRatio P A n j₀
      1 ≤ j₀ ∧ j₀ ≤ J ∧ J ≤ (4*N)^(4*d) ∧
      (∀ j, 2 ≤ j → j ≤ J → ((2*j : ℕ) : ℝ) ≤ binarySchedule A r (j-1)) ∧
      (800*(P : ℝ)^5*(A : ℝ)^2 ≤ √(2*(j₀ : ℝ))) ∧
      ((j₀ : ℝ)*Real.log (1600*(P : ℝ)^5*(A : ℝ)^2) ≤ (J : ℝ)/(50*(n : ℝ))) := by
  obtain ⟨C,hC⟩ := stageCalibration_uniform_power
  let E := 10*C+8*weakGainExponent+12
  obtain ⟨d,hd,dcal⟩ := uniform_dyadic_gain E
  refine ⟨d,hd,?_⟩
  intro N n m A hN hn hnN hm0 hm hA ha j₀ J P r
  let b := gainDyadicBase N
  let l := Nat.clog 2 (2*N)
  let y : ℝ := (b : ℝ)^d
  let p : ℝ := 2*N*Nat.clog 2 (2*J)
  obtain ⟨Jbound,dom⟩ := dcal N hN
  change 4*(N : ℝ)*p^E ≤ y at dom
  have lob : 2*N ≤ b := Nat.le_pow_clog (by decide) _
  have b2 : 2 ≤ b := by omega
  have l1 : 1 ≤ l := by
    by_contra! z
    have z' : l = 0 := by omega
    change 2*N ≤ 2^l at lob
    rw [z',pow_zero] at lob
    omega
  have logJ : (2*J).log2 = l*(4*d)+1 := by
    change (2*(2^l)^(4*d) : ℕ).log2 = _
    rw [← pow_mul,← pow_succ',Nat.log2_eq_log_two,Nat.log_pow (by decide)]
  have clogJ : Nat.clog 2 (2*J) = l*(4*d)+1 := by
    change Nat.clog 2 (2*(2^l)^(4*d)) = _
    rw [← pow_mul,← pow_succ',Nat.clog_pow _ _ (by decide)]
  have p4N : 4*(N : ℝ) ≤ p := by
    have z : (2 : ℝ) ≤ Nat.clog 2 (2*J) := by rw [clogJ]; exact_mod_cast (show 2 ≤ l*(4*d)+1 from Nat.succ_le_succ (show 0 < l*(4*d) by positivity))
    dsimp [p]
    nlinarith only [mul_le_mul_of_nonneg_left z (show 0 ≤ 2*(N : ℝ) by positivity)]
  have p4 : 4 ≤ p := by
    have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [h,p4N]
  have bP : (b : ℝ) ≤ p := by
    apply le_trans _ p4N
    have strict := Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) (by omega : 1 < 2*N)
    change 2^(l-1) < 2*N at strict
    have eq : b = 2^(l-1)*2 := by dsimp [b,gainDyadicBase]; rw [← pow_succ,Nat.sub_add_cancel l1]
    have h : b ≤ 4*N := by omega
    exact_mod_cast h
  have hJ : 1 ≤ J := by
    have h : 0 < b^(4*d) := pow_pos (by omega) _
    exact h
  have P1 : 1 ≤ P := (by decide : 1 ≤ 2).trans
    (stageCalibration_bounds (b := determinantAmplitude n m) hm0 hn hJ le_rfl).1
  have qcap : (2*(N : ℝ)*((2*J).log2+2)) ≤ p^2 := by
    have h : ((2*J).log2+2 : ℝ) ≤ 2*(Nat.clog 2 (2*J) : ℝ) := by
      rw [logJ,clogJ]
      have lv : (1 : ℝ) ≤ ((l*(4*d) : ℕ) : ℝ) := by exact_mod_cast (show 0 < l*(4*d) by positivity)
      push_cast at lv ⊢
      linarith only [lv]
    calc
      _ ≤ 2*p := by dsimp [p]; linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(N : ℝ) by positivity)]
      _ ≤ p^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr (show 2 ≤ p by linarith)) (show 0 ≤ p by linarith)]
  have Pcap : (P : ℝ) ≤ p^(2*C) := by
    have hc : (P : ℝ) ≤ (2*(N : ℝ)*((2*J).log2+2))^C := by exact_mod_cast hC (J := J) hN hnN hm
    exact hc.trans ((pow_le_pow_left₀ (by positivity) qcap C).trans_eq (pow_mul _ _ _).symm)
  have Acap : (A : ℝ) ≤ p^(4*weakGainExponent) := by
    have cast : (A : ℝ) ≤ ((b : ℝ)^weakGainExponent)^4 := by exact_mod_cast ha
    rw [← pow_mul,Nat.mul_comm weakGainExponent 4] at cast
    exact cast.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) bP _)
  have low : (800 : ℝ) ≤ p^12 := (by norm_num : (800 : ℝ) ≤ 4^12).trans (pow_le_pow_left₀ (by norm_num) p4 _)
  have big : 800*(P : ℝ)^5*(A : ℝ)^2 ≤ y := calc
    _ ≤ p^12*(p^(2*C))^5*(p^(4*weakGainExponent))^2 :=
      mul_le_mul (mul_le_mul low (pow_le_pow_left₀ (Nat.cast_nonneg _) Pcap _) (by positivity) (by positivity))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) Acap _) (by positivity) (by positivity)
    _ = p^E := by rw [← pow_mul,← pow_mul,← pow_add,← pow_add]; congr 1; dsimp [E]; omega
    _ ≤ 4*(N : ℝ)*p^E := by
      have nn : (2 : ℝ) ≤ N := by exact_mod_cast hN
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    _ ≤ y := dom
  have bR : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have ypos : 1 ≤ y := one_le_pow₀ bR
  have jEq : (j₀ : ℝ) = y^2 := by
    change ((b^(2*d) : ℕ) : ℝ) = _
    push_cast
    rw [← pow_mul,Nat.mul_comm d 2]
  have JEq : (J : ℝ) = (j₀ : ℝ)^2 := by
    change ((b^(4*d) : ℕ) : ℝ) = ((b^(2*d) : ℕ) : ℝ)^2
    push_cast
    rw [← pow_mul,show (2*d)*2 = 4*d by omega]
  have j1 : 1 ≤ j₀ := by
    have h : 0 < b^(2*d) := pow_pos (by omega) _
    exact h
  have jJ : j₀ ≤ J := by
    change b^(2*d) ≤ b^(4*d)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hH : (4 : ℝ) ≤ 1600*(P : ℝ)^5*(A : ℝ)^2 := by
    have h : (1 : ℝ) ≤ (P : ℝ)^5*(A : ℝ)^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast P1) (n := 5))
      (one_le_pow₀ (by exact_mod_cast hA) (n := 2))
    nlinarith only [h]
  have anchor : ((2*J : ℕ) : ℝ) ≤ binarySchedule A r j₀ := by
    rw [valueSchedule_exact j1 j₀ j1,Nat.min_self,Nat.sub_self,pow_zero,mul_one]
    push_cast
    rw [JEq]
    have four : (4 : ℝ) ≤ 4*(A : ℝ)^2 := by
      have h : (1 : ℝ) ≤ (A : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hA)
      linarith
    calc
      _ ≤ (4 : ℝ)^j₀ := by exact_mod_cast four_pow_ge_twice_sq j₀ j1
      _ = _ * (4 : ℝ)^(j₀-1) := by rw [← pow_succ',Nat.sub_add_cancel j1]
      _ ≤ _ := mul_le_mul four (pow_le_pow_left₀ (by norm_num) hH _) (by positivity) (by positivity)
  have logcap : Real.log (1600*(P : ℝ)^5*(A : ℝ)^2) ≤ y := calc
    _ ≤ Real.log (2*y) := Real.log_le_log (by linarith only [hH]) (by linarith only [big])
    _ = Real.log 2+Real.log y := Real.log_mul (by norm_num) (zero_lt_one.trans_le ypos).ne'
    _ ≤ y := by linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num),
      Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ypos)]
  have ylarge : 50*(n : ℝ) ≤ y := calc
    _ ≤ 4*(N : ℝ)*16 := by
      have nr : (n : ℝ) ≤ N := by exact_mod_cast hnN
      nlinarith only [nr,Nat.cast_nonneg (α := ℝ) N]
    _ ≤ 4*(N : ℝ)*p^E := mul_le_mul_of_nonneg_left
      ((by norm_num : (16 : ℝ) ≤ 4^2).trans
        ((pow_le_pow_left₀ (by norm_num) p4 2).trans
          (pow_le_pow_right₀ (by linarith) (by dsimp [E]; omega)))) (by positivity)
    _ ≤ y := dom
  refine ⟨j1,jJ,Jbound,valueSchedule_growth hn P1 hA anchor,?_,?_⟩
  · rw [jEq]
    exact big.trans (Real.le_sqrt (by positivity) (by positivity) |>.mpr (by nlinarith only [sq_nonneg y]))
  · refine (mul_le_mul_of_nonneg_left logcap (Nat.cast_nonneg _)).trans ?_
    apply (le_div_iff₀ (by positivity)).mpr
    rw [JEq,jEq]
    nlinarith only [mul_le_mul_of_nonneg_left ylarge (show 0 ≤ y^3 by positivity)]

end SubexponentialFiltration
