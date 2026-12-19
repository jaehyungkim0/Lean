import PrimeFiltration.PeriodQuadricTolerance

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix NumberField
open scoped MatrixOrder

variable {E ι ι' υ α : Type} {τ : α → Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Fintype ι] [Fintype ι'] [Fintype υ] [Fintype α] [LinearOrder α] [OrderBot α]
  [DecidableEq ι] [DecidableEq ι'] [∀ a, Fintype (τ a)] [∀ a, DecidableEq (τ a)]
  {C : Calculus E ι ι' υ α τ}

set_option maxHeartbeats 1100000 in
/-- A line of positive degree for the corrected metric is pure. The
proof uses the ordinary field product formula through the intrinsic
positive-line theorem. -/
theorem periodQuadricPure_of_degree_pos (valid : C.Valid) {lam : ℚ} (hlam : 0 < lam)
    {K₀ K : Matrix ι ι E} (pos : TotPos K)
    (unchanged : K - K₀ ∈ C.high)
    (initial : TotLe ((((lam/2 : ℚ)) : E) • C.L.T) K₀)
    (lower : TotLe ((tableauShift lam (Fintype.card ι) : E) • C.L.T) K)
    {major : ∀ a, MForm E (τ a)} (good : ∀ a, a ≠ ⊥ → (C.fil.L a).IsMajorized (major a))
    {ρ : α → ℚ} (hρ : ∀ a, a ≠ ⊥ → (C.eps a : ℝ) * Real.sqrt (major a).s ≤ ρ a)
    (lowCap : (2 * ∑ a ∈ periodQuadricLowSet C, (ρ a : ℝ)) ≤ (lam : ℝ)/16)
    (highCap : (2 * ∑ a ∈ periodQuadricHighSet C, (ρ a : ℝ)) ≤ tableauShift lam (Fintype.card ι))
    {y : ι → E} (hy : y ≠ 0) (hd : 0 < (Metric.ofE K pos).degree (C.L.line y).1) : C.Pure y := by
  classical
  have sigma : 0 < tableauShift lam (Fintype.card ι) :=
    tableauShift_pos hlam (two_pos.trans_le valid.two_le_card)
  have hlamR : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.2 hlam
  have sigmaR : (0 : ℝ) < (tableauShift lam (Fintype.card ι) : ℝ) := Rat.cast_pos.2 sigma
  have nonneg (a : α) (ha : a ≠ ⊥) : 0 ≤ (ρ a : ℝ) :=
    (mul_nonneg (Rat.cast_nonneg.2 (valid.eps_pos a).le) (Real.sqrt_nonneg _)).trans (hρ a ha)
  have highNe (a : α) (ha : a ∈ periodQuadricHighSet C) : a ≠ ⊥ := by
    intro eq
    have h := (Finset.mem_filter.1 ha).2
    have small := (valid.size_lt_two a).2 eq
    unfold eStar at h
    omega
  refine valid.pure_of_deg_pos good pos hy hd ?_
  intro a ha top v
  have hT := C.L.over.squaredNormAt_eq v y ▸ C.L.metric.squaredNormAt_nonneg v y
  have quad {x : ℚ} {J : Matrix ι ι E} (hJ : TotLe ((x : E) • C.L.T) J) :
      x * v (y ⬝ᵥ C.L.T *ᵥ y) ≤ v (y ⬝ᵥ J *ᵥ y) := by
    simpa [quad_apply, ← map_form, smul_mulVec] using quad_mono (smul_totLe_iff.1 hJ v) (atPlace v y)
  apply (mul_le_mul_of_nonneg_right (hρ a ha) hT).trans
  by_cases hs : C.size a < eStar C.t
  · have membership : a ∈ periodQuadricLowSet C := by simp [periodQuadricLowSet, ha, hs]
    have s := Finset.single_le_sum
      (fun b hb => nonneg b (Finset.mem_filter.1 hb).2.1) membership
    have cap : (ρ a : ℝ) ≤ ((lam/2 : ℚ) : ℝ) := by push_cast; linarith [hlamR]
    have eq := valid.apply_eq_zero unchanged fun b hb =>
      top b (lt_of_not_ge fun le => (valid.size_mono le).not_gt (hs.trans_le hb))
    rw [sub_mulVec, dotProduct_sub, sub_eq_zero] at eq
    exact (mul_le_mul_of_nonneg_right cap hT).trans (eq ▸ quad initial)
  · have membership : a ∈ periodQuadricHighSet C := by simp [periodQuadricHighSet, not_lt.1 hs]
    have s := Finset.single_le_sum (fun b hb => nonneg b (highNe b hb)) membership
    have cap : (ρ a : ℝ) ≤ tableauShift lam (Fintype.card ι) := by linarith [sigmaR]
    exact (mul_le_mul_of_nonneg_right cap hT).trans (quad lower)

end PrimeFiltration.OneField
