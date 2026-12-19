import PrimeFiltration.PeriodTableauTerminal

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix NumberField
open scoped MatrixOrder

/-- A dyadic stopping time that makes the remaining low-shape projection
fit the terminal correction budget. -/
def tableauRoundCount (r c : ℕ) : ℕ := (48*r*(c+1)).log2 + 1

/-- The shift leaves a positive terminal residual within the final
correction budget. -/
def tableauShift (lam : ℚ) (r : ℕ) : ℚ := lam / (16*r)

theorem tableauRoundCount_pos (r c : ℕ) : 0 < tableauRoundCount r c := Nat.succ_pos _

theorem tableauShift_pos {lam : ℚ} (hlam : 0 < lam) {r : ℕ} (hr : 0 < r) :
    0 < tableauShift lam r := by
  unfold tableauShift
  positivity

theorem tableauRoundCount_spec {lam : ℚ} (hlam : 0 < lam) {r c : ℕ} (hr : 0 < r) :
    ((2:ℝ)^tableauRoundCount r c)⁻¹ * ((c : ℝ)*(2*(lam : ℝ)) + ((3*lam : ℚ) : ℝ)/2^5) ≤
      (tableauShift lam r : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have lamPos : (0 : ℝ) < lam := by exact_mod_cast hlam
  let m := 48*r*(c+1)
  have hm : 0 < m := by dsimp [m]; positivity
  have count : m ≤ 2^tableauRoundCount r c := ((Nat.log2_lt hm.ne').1 (Nat.lt_succ_self _)).le
  have countR : 48 * (r : ℝ) * ((c : ℝ)+1) ≤ 2^tableauRoundCount r c := by
    have cast : (m : ℝ) ≤ 2^tableauRoundCount r c := by exact_mod_cast count
    simpa [m] using cast
  have hbig : (0 : ℝ) < 2^tableauRoundCount r c := by positivity
  rw [show (tableauShift lam r : ℝ) = (lam : ℝ)/(16*r) by simp [tableauShift]]
  rw [inv_mul_le_iff₀ hbig, ← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ) < 16*r)]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_right countR lamPos.le)
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ r * lam) (Nat.cast_nonneg (α := ℝ) c)]

theorem tableauRound_trace_budget (lam : ℚ) (hlam : 0 < lam) (r c batch Θ : ℕ) (hr : 0 < r)
    (quality : 6*tableauRoundCount r c*batch^2 + 1 ≤ Θ) :
    2 * ((tableauRoundCount r c * batch : ℕ) : ℝ) * ((batch : ℝ)*((3*lam : ℚ) : ℝ)) +
      (2*r : ℝ) * (5*tableauShift lam r) ≤ (Θ : ℝ) * lam := by
  have rr : (0 : ℝ) < r := by exact_mod_cast hr
  have lam' : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hΘ : (6 : ℝ)*tableauRoundCount r c*(batch : ℝ)^2 + 1 ≤ Θ := by exact_mod_cast quality
  have shift : ((tableauShift lam r : ℚ) : ℝ) = (lam : ℝ)/(16*r) := by simp [tableauShift]
  rw [show (5 * tableauShift lam r : ℝ) = 5*(tableauShift lam r : ℝ) by rfl, shift]
  have last : (2*r : ℝ)*(5*((lam : ℝ)/(16*r))) = 5*(lam : ℝ)/8 := by
    field_simp
    ring
  rw [last]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hΘ lam'.le]

variable {E I J W α : Type} {κ : α → Type} [Field E] [NumberField E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W]
    [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (κ a)]

/-- The projection estimate used to initialize the stopping-time bound,
over an arbitrary totally real field. -/
theorem tableauInitialProjection_bound (C : Calculus E I J W α κ) (valid : C.Valid)
    (K : Matrix I I E) (symm : K.IsSymm) (v : Place E) {lam : ℝ} (lamPos : 0 ≤ lam)
    (lo : 0 ≤ K.map v) (hi : K.map v ≤ (2*lam) • C.L.T.map v) :
    NormLe (C.L.T.map v) ((C.proj K).map v) (C.cStar * (2*lam)) := by
  obtain ⟨Z,_,unit,norm_le⟩ := valid.low v
  have psd := Matrix.nonneg_iff_posSemidef.1 lo
  have herm_le {z} (hz : hermitianProduct (C.L.T.map v) z = 1) :
      hermitianProduct (K.map v) z ≤ 2*lam := by
    simpa [hz] using hermitianProduct_mono hi z
  refine norm_le K (valid.mem_space.2 symm) _ (by positivity) fun z hz =>
    le_of_sq_le_sq ?_ (by positivity)
  calc
    _ ≤ hermitianProduct (K.map v) z.1 * hermitianProduct (K.map v) z.2 := normSq_complexBilin_le _ _ psd
    _ ≤ (2*lam)^2 := by
      rw [pow_two]
      exact mul_le_mul (herm_le (unit z hz).1) (herm_le (unit z hz).2)
        (hermitianProduct_nonneg psd _) (by positivity)

end PrimeFiltration.OneField
