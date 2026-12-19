import SubexponentialFiltration.QuadricShear
import SubexponentialFiltration.Recursion

namespace SubexponentialFiltration

open QL QL.P01 QL.Descent Module NumberField PrimeFiltration OneField

/-- Compute the dyadic aspect multiplier from the floor square root and
an integer ceiling logarithm. Its value is strictly above the real square
root of the positive tensor degree. -/
def binaryAspectMultiplier (m : ℕ) : ℕ :=
  2^(Nat.clog 2 (m.sqrt+1))

theorem binaryAspectMultiplier_spec {m : ℕ} (hm : 1 ≤ m) :
    let w := binaryAspectMultiplier m
    IsPow2 (w : ℚ) ∧ Real.sqrt m ≤ (w : ℝ) ∧ (w : ℝ) ≤ 2*Real.sqrt m := by
  intro w
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hS : 1 ≤ m.sqrt := Nat.sqrt_pos.2 (by omega)
  let l := Nat.clog 2 (m.sqrt+1)
  have hl : 1 ≤ l := by
    by_contra! h
    have hlo : l = 0 := by omega
    have bad : m.sqrt+1 ≤ 2^l := Nat.le_pow_clog (by decide) _
    rw [hlo, pow_zero] at bad
    omega
  have lo : m.sqrt+1 ≤ w := Nat.le_pow_clog (by decide) _
  have hi : w ≤ 2*m.sqrt := by
    have q := Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ))
      (by omega : 1 < m.sqrt+1)
    change 2^(l-1) < m.sqrt+1 at q
    have eq : 2^(l-1) * 2 = w := by
      change 2^(l-1) * 2 = 2^l
      rw [← pow_succ, Nat.sub_add_cancel hl]
    omega
  have hSlo : (m.sqrt : ℝ) ≤ Real.sqrt m := by
    apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2
    exact_mod_cast Nat.sqrt_le' m
  have hShi : Real.sqrt m ≤ (m.sqrt : ℝ)+1 := by
    have shape : (m : ℝ) < ((m.sqrt : ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' m
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, shape.le⟩)
  refine ⟨?_, hShi.trans (by exact_mod_cast lo),
    (by exact_mod_cast hi : (w : ℝ) ≤ 2*(m.sqrt : ℝ)).trans (by gcongr)⟩
  exact ⟨(l : ℤ), by simp [w, binaryAspectMultiplier, l]⟩

/-- An explicit sufficient scale separation for Gaussian smoothing and
for dominance of the pulled-back plane form. -/
theorem ascent_scale_separation {N d Θ lam I R : ℝ}
    (hN : 1 ≤ N) (hd : 1 ≤ d) (hΘ : 0 ≤ Θ) (hlam : 0 < lam) (hI : 0 < I) (hR : 1 ≤ R)
    (wide : 512*d*N^2*(Θ+1)*R^2*lam ≤ I^2) :
    let c := lam/I^2
    0 < c ∧ c ≤ 1 ∧ c ≤ 2/9*(1/R) ∧
      128*d*N*(Θ*lam)/((3/4 : ℝ)*I)^2 + 256*d*N*c/2 ≤ 1/(N*R^2) := by
  intro c
  have cp : 0 < c := by dsimp [c]; positivity
  have cBound : c ≤ 1/(512*d*N^2*(Θ+1)*R^2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    convert wide using 1
    · ring
    · ring
  have scale : (1 : ℝ) ≤ d*N^2*(Θ+1)*R := by
    apply one_le_mul_of_one_le_of_one_le _ hR
    apply one_le_mul_of_one_le_of_one_le _ (by linarith)
    exact one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hN)
  have cR : c ≤ 2/9*(1/R) := by
    refine cBound.trans ((div_le_iff₀ (by positivity)).2 ?_)
    have h := mul_le_mul_of_nonneg_left scale (by norm_num : (0 : ℝ) ≤ 1024/9)
    convert (by linarith only [h] : (1:ℝ) ≤ 1024/9*(d*N^2*(Θ+1)*R)) using 1
    field_simp
    ring
  refine ⟨cp,cR.trans ?_,cR,?_⟩
  · have h : 1/R ≤ 1 := (div_le_one (by positivity)).2 hR
    linarith only [mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2/9)]
  · have sig : 0 < N*R^2 := by positivity
    apply (le_div_iff₀ sig).2
    have eq :
        (128*d*N*(Θ*lam)/((3/4 : ℝ)*I)^2 + 256*d*N*c/2)*(N*R^2) =
          ((2048/9)*Θ+128)*d*N^2*R^2*lam/I^2 := by
      dsimp [c]
      field_simp
      ring
    rw [eq]
    apply (div_le_one (by positivity)).2
    refine le_trans ?_ wide
    have h := mul_le_mul_of_nonneg_right (show (2048/9 : ℝ)*Θ+128 ≤ 512*(Θ+1) by linarith)
      (show 0 ≤ d*N^2*R^2*lam by positivity)
    convert h using 1 <;> ring

end SubexponentialFiltration
