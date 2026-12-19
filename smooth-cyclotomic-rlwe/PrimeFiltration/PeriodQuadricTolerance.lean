import PrimeFiltration.PeriodQuadricInput
import PrimeFiltration.PeriodLatticeRoundingTolerance

namespace PrimeFiltration.OneField
open QL QL.Descent NumberField Matrix RankOne

/-- A uniform real upper coefficient for the written rational tolerances. -/
noncomputable def periodQuadricErrorFactor (p n m : ℕ) : ℝ :=
  16 * p * n * Real.sqrt (periodRootLog (n*m))

variable {E ι ι' υ α : Type} {τ : α → Type} [Field E] [NumberField E]
  [Fintype ι] [Fintype ι'] [Fintype υ] [Fintype α] [LinearOrder α] [OrderBot α]
  [DecidableEq ι] [DecidableEq ι'] [∀ a, Fintype (τ a)]
  {C : Calculus E ι ι' υ α τ}

noncomputable def periodQuadricHighSet (C : Calculus E ι ι' υ α τ) : Finset α :=
  Finset.univ.filter fun a => eStar C.t ≤ C.size a

/-- The deterministic rational tolerances at all shapes use the actual
scale of the supplied majorant and the intrinsic epsilon. -/
noncomputable def periodQuadricTolerance (C : Calculus E ι ι' υ α τ) (p : ℕ)
    (scale : α → ℚ) (a : α) : ℚ :=
  writtenRoundingTolerance p (Module.finrank ℚ E) C.nZ (C.eps a) (scale a)

private theorem periodQuadricWeightedSum_le (valid : C.Valid) {scale : α → ℚ} {x b : ℝ}
    {B : Finset α} (hb : 0 < b)
    (weighted : ∑ a with a ≠ ⊥, (C.w a : ℝ) * Real.sqrt (scale a) ≤ x)
    (hB : ∀ a ∈ B, a ≠ ⊥ ∧ (C.w a : ℝ) = b * (C.eps a : ℝ)) :
    ∑ a ∈ B, (C.eps a : ℝ) * Real.sqrt (scale a) ≤ x/b := by
  rw [le_div_iff₀' hb, Finset.mul_sum]
  have hw (a : α) : 0 ≤ (C.w a : ℝ) := by
    have he := valid.eps_pos a
    simp only [Calculus.w]
    split_ifs <;> positivity
  refine (Finset.sum_congr rfl fun a ha => ?_).le.trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => by simp [(hB a ha).1])
      fun a _ _ => mul_nonneg (hw a) (Real.sqrt_nonneg _)).trans weighted)
  rw [(hB a ha).2, mul_assoc]

set_option maxHeartbeats 1200000 in
/-- The weighted approximation inequality supplies both rounding error
budgets. The conductor and field-degree dependence is explicit. -/
theorem periodQuadricTolerance_spec (valid : C.Valid) {p : ℕ} {scale : α → ℚ}
    {x : ℝ} {lam : ℚ} (hx : 0 < x)
    (hs : ∀ a, a ≠ ⊥ → 0 < scale a)
    (weighted : ∑ a with a ≠ ⊥, (C.w a : ℝ) * Real.sqrt (scale a) ≤ x)
    (budget : 32 * periodQuadricErrorFactor p (Module.finrank ℚ E) C.nZ * x ≤ (lam : ℝ)) :
    let ρ := periodQuadricTolerance C p scale
    (∀ a, a ≠ ⊥ → latticeRoundingTheta p (Module.finrank ℚ E) C.nZ * Real.sqrt (scale a) *
      C.fil.ε a ≤ ρ a) ∧
    (2 * ∑ a ∈ periodQuadricLowSet C, (ρ a : ℝ)) ≤ (lam : ℝ)/16 ∧
    (2 * ∑ a ∈ periodQuadricHighSet C, (ρ a : ℝ)) ≤ tableauShift lam (Fintype.card ι) := by
  intro ρ
  let A := periodQuadricErrorFactor p (Module.finrank ℚ E) C.nZ
  let M : ℝ := (3*(C.j : ℝ))^C.t
  have hA : 0 ≤ A := by dsimp [A, periodQuadricErrorFactor]; positivity
  have hCard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast two_pos.trans_le valid.two_le_card
  have cardBound : (Fintype.card ι : ℝ) ≤ M := by dsimp [M]; exact_mod_cast valid.card_le
  have hM : 0 < M := hCard.trans_le cardBound
  have low (a : α) (ha : a ∈ periodQuadricLowSet C) : a ≠ ⊥ ∧ (C.w a : ℝ) = 1 * (C.eps a : ℝ) := by
    have h := Finset.mem_filter.1 ha
    exact ⟨h.2.1, by simp [Calculus.w, h.2.2]⟩
  have high (a : α) (ha : a ∈ periodQuadricHighSet C) : a ≠ ⊥ ∧ (C.w a : ℝ) = M * (C.eps a : ℝ) := by
    have h : eStar C.t ≤ C.size a := (Finset.mem_filter.1 ha).2
    refine ⟨fun e => ?_, by simp [Calculus.w, not_lt.2 h, M]⟩
    have small := (valid.size_lt_two a).2 e
    unfold eStar at h
    omega
  have relative (a : α) (ha : a ≠ ⊥) :=
    writtenRoundingTolerance_spec p (Module.finrank ℚ E) C.nZ Module.finrank_pos
      (Nat.succ_le_iff.1 valid.one_le_nZ) (valid.eps_pos a).le (hs a ha)
  have sumBound {B : Finset α} {s : ℝ} (hB : ∀ a ∈ B, a ≠ ⊥)
      (bound : ∑ a ∈ B, (C.eps a : ℝ) * Real.sqrt (scale a) ≤ s) :
      (2 * ∑ a ∈ B, (ρ a : ℝ)) ≤ 2 * A * s := by
    calc
      _ ≤ 2 * ∑ a ∈ B, A * ((C.eps a : ℝ) * Real.sqrt (scale a)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum fun a ha => (relative a (hB a ha)).2.trans_eq (by
          dsimp [A, periodQuadricErrorFactor]; ring)
      _ = 2 * A * ∑ a ∈ B, (C.eps a : ℝ) * Real.sqrt (scale a) := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity)
  refine ⟨fun a ha => ?_, ?_, ?_⟩
  · rw [valid.eps_eq]
    exact (relative a ha).1
  · have s := periodQuadricWeightedSum_le valid one_pos weighted low
    have h := sumBound (fun a ha => (low a ha).1) (by simpa only [div_one] using s)
    exact h.trans (by linarith)
  · have s := periodQuadricWeightedSum_le valid hM weighted high
    apply (sumBound (fun a ha => (high a ha).1) s).trans
    have hBase : 2*A*x ≤ (lam : ℝ)/16 := by linarith
    have hLam : 0 ≤ (lam : ℝ) := (mul_nonneg (mul_nonneg (by norm_num) hA) hx.le).trans budget
    have cast : (tableauShift lam (Fintype.card ι) : ℝ) = (lam : ℝ)/16/(Fintype.card ι : ℝ) := by
      unfold tableauShift
      push_cast
      rw [div_div]
    rw [cast]
    calc
      _ = (2*A*x)/M := by ring
      _ ≤ ((lam : ℝ)/16)/M := div_le_div_of_nonneg_right hBase hM.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hCard cardBound

end PrimeFiltration.OneField
