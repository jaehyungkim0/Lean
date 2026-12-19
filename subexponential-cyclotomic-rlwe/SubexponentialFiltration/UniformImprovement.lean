import SubexponentialFiltration.UniformCalibration
import SubexponentialFiltration.UniformGain
import SubexponentialFiltration.GainRoot

namespace SubexponentialFiltration

open QL PrimeFiltration OneField Real

/-- Dyadic ambient growth parameter and its associated final ascent index. -/
def gainDyadicBase (N : ℕ) : ℕ := 2^Nat.clog 2 (2*N)

def gainLastIndex (N d : ℕ) : ℕ := gainDyadicBase N^(4*d)/2

private theorem gainIndex_double {N d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2*gainLastIndex N d = gainDyadicBase N^(4*d) := by
  have l : 1 ≤ Nat.clog 2 (2*N) := by
    have h := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2*N)
    by_contra! no
    rw [show Nat.clog 2 (2*N) = 0 by omega,pow_zero] at h
    omega
  have even : 2 ∣ gainDyadicBase N^(4*d) := by
    unfold gainDyadicBase
    rw [← pow_mul]
    exact dvd_pow_self 2 (by positivity : Nat.clog 2 (2*N)*(4*d) ≠ 0)
  exact Nat.mul_div_cancel' even

/-- For a polynomially bounded choice of maximum degree, the actual
encoded sweep improves the quality by a dyadic factor at least twice
the ambient field degree. The final inequality includes the additive
cost of integrally rescaling the degree-one form. -/
theorem uniformImprovement_arithmetic :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ {N n m A : ℕ}, 2 ≤ N → n ≤ N → m ≤ 2*N^2 →
      let b := gainDyadicBase N
      let J := gainLastIndex N d
      let R := b^d
      let P := stageCalibration m n J (determinantAmplitude n m)
      let Z := gainRoot P A R
      2*J ≤ (4*N)^(4*d) ∧ 2*N ≤ b ∧
      ∀ {X : ℚ}, 1 ≤ X → R^4 ≤ A →
        descentTarget P 18 1 (X*Z)/2+10/9 ≤ ((2*(A : ℚ))/(b : ℚ))*X := by
  obtain ⟨C,hc⟩ := stageCalibration_uniform_power
  obtain ⟨d,hd,degree⟩ := uniform_dyadic_gain (150*C+151)
  refine ⟨d,hd,?_⟩
  intro N n m A hN hn hm b J R P Z
  have bLower : 2*N ≤ b := Nat.le_pow_clog (by decide) _
  have bTwo : 2 ≤ b := by omega
  have double : 2*J = b^(4*d) := gainIndex_double hN hd
  have bR : b ≤ R := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b) hd
  have r1 : 1 ≤ R := by omega
  have r4 : R^4 = 2*J := by
    change (b^d)^4 = 2*J
    rw [double,← pow_mul,Nat.mul_comm d 4]
  have hJ : 1 ≤ J := by
    have pos : 0 < R^4 := pow_pos r1 _
    omega
  obtain ⟨Dcap,growth⟩ := degree N hN
  let q := (2*N*((2*J).log2+2) : ℕ)
  let p := 2*(N : ℝ)*Nat.clog 2 (2*b^(4*d))
  have qlog : (2*J).log2+2 = Nat.clog 2 (2*b^(4*d))+1 := by
    rw [double]
    dsimp only [b,gainDyadicBase]
    rw [← pow_mul,← pow_succ',Nat.log2_eq_log_two,Nat.log_pow (by decide : 1 < (2 : ℕ)),
      Nat.clog_pow _ _ (by decide)]
  have logOne : 1 ≤ Nat.clog 2 (2*b^(4*d)) := by
    have hh := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2*b^(4*d))
    by_contra! h
    rw [show Nat.clog 2 (2*b^(4*d)) = 0 by omega,pow_zero] at hh
    have : 0 < b^(4*d) := by positivity
    omega
  have p2 : 2 ≤ p := by
    dsimp only [p]
    have N2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have lg : (1 : ℝ) ≤ ↑(Nat.clog 2 (2*b^(4*d))) := by exact_mod_cast logOne
    have h := mul_le_mul N2 lg (by norm_num) (Nat.cast_nonneg (α := ℝ) N)
    nlinarith only [h]
  have qbound : (q : ℝ) ≤ p^2 := by
    have logTwice : ((2*J).log2 : ℝ)+2 ≤ 2*(Nat.clog 2 (2*b^(4*d)) : ℝ) := by
      have e : ((2*J).log2 : ℝ)+2 = (Nat.clog 2 (2*b^(4*d)) : ℝ)+1 := by exact_mod_cast qlog
      have z : (1 : ℝ) ≤ (Nat.clog 2 (2*b^(4*d)) : ℝ) := by exact_mod_cast logOne
      linarith only [e,z]
    calc
      _ ≤ 2*p := by
        dsimp only [q,p]
        push_cast
        calc
          _ ≤ 2*(N : ℝ)*(2*(Nat.clog 2 (2*b^(4*d)) : ℝ)) :=
            mul_le_mul_of_nonneg_left logTwice (by positivity)
          _ = _ := by ring
      _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr p2) (show 0 ≤ p by linarith)]
  have Pcap : (P : ℝ) ≤ p^(2*C) := by
    have PH : (P : ℝ) ≤ (q : ℝ)^C := by exact_mod_cast hc (J := J) hN hn hm
    exact PH.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) qbound _).trans_eq (pow_mul _ _ _).symm)
  refine ⟨double.trans_le Dcap,bLower,?_⟩
  intro X hX large
  have pOne : 1 ≤ P := by
    have pos : 0 < P := by unfold P stageCalibration; positivity
    exact pos
  obtain ⟨_,_,_,zBound⟩ := gainRoot_spec pOne r1 r4 large
  apply (Rat.cast_le (K := ℝ)).mp
  unfold descentTarget descentEnvelope
  push_cast
  have X1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have Rp : (0 : ℝ) < R := by positivity
  have bp : (0 : ℝ) < b := by positivity
  have cost : (80 : ℝ)*4^72*(P : ℝ)^75*(b : ℝ) ≤ R := by
    have bp' : (b : ℝ) ≤ 4*(N : ℝ) := by
      have upper : b ≤ 4*N := by
        let l := Nat.clog 2 (2*N)
        have ll : 1 ≤ l := by
          have hh := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2*N)
          by_contra! h
          change l < 1 at h
          change 2*N ≤ 2^l at hh
          rw [show l = 0 by omega,pow_zero] at hh
          omega
        have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) (by omega : 1 < 2*N)
        change 2^(l-1) < 2*N at hh
        change 2^l ≤ 4*N
        rw [← Nat.sub_add_cancel ll,pow_succ]
        omega
      exact_mod_cast upper
    have cc : (80 : ℝ)*4^72 ≤ p^151 :=
      (by norm_num : (80 : ℝ)*4^72 ≤ 2^151).trans (pow_le_pow_left₀ (by norm_num) p2 _)
    have pq : (P : ℝ)^75 ≤ p^(150*C) := by
      simpa only [← pow_mul, show 2*C*75 = 150*C by ring] using
        pow_le_pow_left₀ (Nat.cast_nonneg _) Pcap 75
    calc
      _ ≤ (p^151*p^(150*C))*(4*(N : ℝ)) := by gcongr
      _ = 4*(N : ℝ)*p^(150*C+151) := by
        rw [mul_comm (p^151),← pow_add,mul_comm]
      _ ≤ _ := by
        have eq : (b : ℝ)^d = R := by exact_mod_cast (rfl : b^d = R)
        exact growth.trans_eq eq
  have hAB : (2 : ℝ) ≤ (A : ℝ)/b := by
    apply (le_div_iff₀ bp).2
    have r2 : (2 : ℝ) ≤ R := by exact_mod_cast bTwo.trans bR
    have br : (b : ℝ) ≤ R := by exact_mod_cast bR
    have rr : (R : ℝ)^4 ≤ A := by exact_mod_cast large
    have sq : (R : ℝ)^2 ≤ (R : ℝ)^4 := pow_le_pow_right₀ (by linarith only [r2]) (by decide)
    nlinarith only [br,r2,rr,sq,mul_nonneg (sub_nonneg.mpr r2) Rp.le]
  have gainCap : (Z : ℝ)*((4 : ℝ)*P)^72/2 ≤ (A : ℝ)/b := by
    calc
      _ ≤ (160*(P : ℝ)^3*A/R)*((4 : ℝ)*P)^72/2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right zBound (by positivity)) (by norm_num)
      _ = (80*4^72*(P : ℝ)^75*A)/R := by ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ Rp bp]
        have hi := mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg (α := ℝ) A)
        convert hi using 1 <;> ring
  have final := mul_le_mul_of_nonneg_right gainCap (Rat.cast_nonneg.mpr (zero_le_one.trans hX))
  have additive : (10/9 : ℝ) ≤ ((A : ℝ)/b)*(X : ℝ) := by
    have h := mul_le_mul hAB X1 (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (A : ℝ)/b)
    norm_num at h
    linarith only [h]
  rw [pow_one,show (2 : ℝ)*(P : ℝ)*2 = 4*(P : ℝ) by ring]
  convert add_le_add final additive using 1 <;> ring

end SubexponentialFiltration
