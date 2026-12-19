import PrimeFiltration.PeriodSketchBudget
import PrimeFiltration.PeriodSketchSuccess

namespace PrimeFiltration.OneField
open QL QL.Descent Module NumberField Matrix Finset ProbabilityTheory Real
open scoped MatrixOrder

/-- The two finite-net error terms are each at most one quarter at the
indicated sample and functional cutoffs. -/
theorem sketchTail_half {n s M : ℕ} {b H ε : ℝ} (hb : 0 < b)
    (hH : 4*b*log (8*((n : ℝ)+1)*(M+1)*(s+1)) ≤ H^2)
    (hs : 32*log (16*((n : ℝ)+1)*(M+1)) ≤ ε^2*s) :
    2*(n : ℝ)*M*s*exp (-(H^2)/(4*b)) +
      4*(n : ℝ)*M*exp (-(ε^2*s)/32) ≤ 1/2 := by
  let a : ℝ := 8*((n : ℝ)+1)*(M+1)*(s+1)
  let d : ℝ := 16*((n : ℝ)+1)*(M+1)
  have a0 : 0 < a := by dsimp [a]; positivity
  have d0 : 0 < d := by dsimp [d]; positivity
  have aExp : exp (-(H^2)/(4*b)) ≤ a⁻¹ := by
    rw [← exp_log a0, ← exp_neg]
    apply exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    simpa only [a, mul_comm (log _)] using hH
  have dExp : exp (-(ε^2*s)/32) ≤ d⁻¹ := by
    rw [← exp_log d0, ← exp_neg]
    apply exp_le_exp.mpr
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by norm_num)]
    simpa only [d, mul_comm (log _)] using hs
  calc
    _ ≤ 2*(n : ℝ)*M*s*a⁻¹ + 4*(n : ℝ)*M*d⁻¹ := by
      exact add_le_add (mul_le_mul_of_nonneg_left aExp (by positivity))
        (mul_le_mul_of_nonneg_left dExp (by positivity))
    _ ≤ 1/4 + 1/4 := by
      apply add_le_add
      · rw [← div_eq_mul_inv, div_le_iff₀ a0]
        dsimp [a]
        nlinarith only [show (0 : ℝ) ≤ n by positivity, show (0 : ℝ) ≤ M by positivity,
          show (0 : ℝ) ≤ s by positivity, show (0 : ℝ) ≤ n * (M : ℝ) by positivity,
          show (0 : ℝ) ≤ n * (s : ℝ) by positivity, show (0 : ℝ) ≤ M * (s : ℝ) by positivity]
      · rw [← div_eq_mul_inv, div_le_iff₀ d0]
        dsimp [d]
        nlinarith only [show (0 : ℝ) ≤ n by positivity, show (0 : ℝ) ≤ M by positivity]
    _ = _ := by norm_num

variable {p n r u d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    {α : Type} {ι : α → Type} [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (ι a)]

/-- An exact written sketch trial rejects with probability at most one
half, given a valid descent calculus and the specified metric, loss and
sample bounds. Both arithmetic precisions and the mesh are computed. -/
theorem periodSketch_reject_half {s : ℕ}
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : Place F) (C : Calculus F (Fin r) (Fin u) (Fin d) α ι) (valid : C.Valid)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (liftCap : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (hs : 0 < s) (b ρ G M loss : ℚ) {H ε : ℝ}
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hLoss : 0 < loss) (hH : 0 ≤ H)
    (hb : 0 < b) (hε : 0 < ε) (hε4 : ε ≤ 4)
    (project : (P.map θ.equivFun.symm)ᵀ = C.projMat)
    (lift : ∀ x : Fin r → F, Matrix.ofPairs (L.map θ.equivFun.symm *ᵥ x) = C.lift₀ x)
    (projectCap : cap.map θ.equivFun.symm = (((b / 2^5 : ℚ) : F) • C.L.T))
    (liftCap_eq : liftCap.map θ.equivFun.symm = (ρ : F) • C.L'.T)
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef)
    (upper : ∀ v : Place F, ((B.map θ.equivFun.symm).map v) ≤ (b : ℝ) • C.L.T.map v)
    (diag : ∀ v : Place F, ∀ j, (b : ℝ) * (C.L.T.map v) j j ≤ (G : ℝ))
    (coord : ∀ v : Place F, ∀ z, hermitianProduct (C.L.T.map v) z = 1 → ∑ j, ‖z j‖ ≤ (M : ℝ))
    (capOK : (H + (loss : ℝ)) * 2^C.t ≤ (ρ : ℝ))
    (tolOK : C.cStar * (√2 * ε * b + (loss : ℝ) * (2 * H + loss)) ≤ (b : ℝ) / 2^5)
    (rowSize : 4*(b : ℝ)*log (8*((n : ℝ)+1)*((3 * C.nZ : ℕ)+1)*(s+1)) ≤ H^2)
    (sampleCount : 32*log (16*((n : ℝ)+1)*((3 * C.nZ : ℕ)+1)) ≤ ε^2*s) :
    let tables := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let q := sketchBudgetExponent p n r G M loss
    let trial := precisionPeriodTrial p q (2^q) s (writeCells A) B
    (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob
      {bits | ¬ periodSketchAccept tables P L B cap liftCap (trial.2 bits)} ≤ 1/2 := by
  let q := sketchBudgetExponent p n r G M loss
  have g0 : (0 : ℝ) ≤ G := by exact_mod_cast hG
  have d0 : (0 : ℝ) ≤ loss := by exact_mod_cast hLoss.le
  have eval (v : Place F) (z : Fin r → ℂ) (hz : hermitianProduct (C.L.T.map v) z = 1) :=
    sketchBudgetExponent_correct p n r G M loss hG hM hLoss
      (Finset.sum_nonneg (fun j _ => norm_nonneg (z j))) (coord v z hz)
  refine (precisionPeriodTrial_not_accept hz pres size realField v₀ C valid P L B cap liftCap q (2^q)
    (by positivity) hs b ρ g0 hH d0 hb hε hε4 project lift projectCap liftCap_eq psd upper diag capOK tolOK eval).trans ?_
  simpa only [Fintype.card_fin] using sketchTail_half (n := n) (s := s) (M := 3 * C.nZ)
    (b := (b : ℝ)) (by exact_mod_cast hb) rowSize sampleCount

end PrimeFiltration.OneField
