import PrimeFiltration.PeriodSquareTolerance

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Square Real

/-- A bound on the multiplicative square-root loss in period coordinates. -/
noncomputable def periodSquareLoss {δ : ℕ} (p n : ℕ) (ν : Shape δ) : ℝ :=
  128 * Fintype.card (Path ν ν) * dimV ν *
    periodQuadricErrorFactor p n (mRoot δ ν.cols) * (1 + ν.cols : ℝ)^(2*δ^2)

theorem periodSquareLoss_pos {δ : ℕ} (p n : ℕ) (ν : Shape δ) (hp : 0 < p) (hn : 0 < n) :
    0 < periodSquareLoss p n ν := by
  have path : (0 : ℝ) < Fintype.card (Path ν ν) := by exact_mod_cast Fintype.card_pos
  have dim : (0 : ℝ) < dimV ν := by exact_mod_cast dimV_pos ν
  unfold periodSquareLoss periodQuadricErrorFactor
  have lg : (0 : ℝ) < RankOne.periodRootLog (n*mRoot δ ν.cols) := by
    exact_mod_cast (Nat.succ_pos (20*(n*mRoot δ ν.cols)).log2)
  positivity

theorem periodSquareScale_le {δ : ℕ} {ν : Shape δ} [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (p n : ℕ) (hn : 0 < n) (hν : ν ≠ 0)
    (s : Path ν ν → ℚ) (spos : ∀ a, 0 < s a) (Ω : ℝ) (hs : ∀ a, log (s a) ≤ Ω)
    (X : ℚ) (hX : Near X (16 * ∑ a, (writtenSquareTolerance p n (mRoot δ ν.cols) (epsRootSq a) (s a) : ℝ))) :
    (5/4 * X * dimV ν : ℝ) ≤ periodSquareLoss p n ν * exp (Ω/2) := by
  let m := mRoot δ ν.cols
  let A := periodQuadricErrorFactor p n m
  let e : ℝ := (1 + ν.cols : ℝ)^(2*δ^2)
  let ρ (a : Path ν ν) := writtenSquareTolerance p n m (epsRootSq a) (s a)
  have a0 : 0 ≤ A := by unfold A periodQuadricErrorFactor; positivity
  have hm : 0 < m := (one_le_mRoot δ ν.cols).trans_lt' zero_lt_one
  have each (a : Path ν ν) : (ρ a : ℝ) ≤ A*e*exp (Ω/2) := by
    refine (writtenSquareTolerance_spec p n m hn hm a (spos a)).2.trans ?_
    have eps : epsRoot a ≤ e := epsRoot_le_pow hν a
    have sqrt : Real.sqrt (s a : ℝ) ≤ exp (Ω/2) :=
      exp_half Ω ▸ sqrt_le_sqrt (le_exp_of_log_le (hs a))
    gcongr
  have sum : (∑ a, (ρ a : ℝ)) ≤ Fintype.card (Path ν ν) * (A*e*exp (Ω/2)) := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun a => (ρ a : ℝ)) _ (fun a _ => each a)
  have x : (X : ℝ) ≤ 4 * (16 * (Fintype.card (Path ν ν) * (A*e*exp (Ω/2)))) :=
    hX.le_four.trans (by gcongr)
  calc
    _ ≤ (5/4 : ℝ) * (4 * (16 * (Fintype.card (Path ν ν) * (A*e*exp (Ω/2))))) * dimV ν := by gcongr
    _ = 80 * (Fintype.card (Path ν ν) * dimV ν * A*e*exp (Ω/2)) := by ring
    _ ≤ _ := by
      change _ ≤ 128 * Fintype.card (Path ν ν) * dimV ν * A * e * exp (Ω/2)
      rw [show (128 : ℝ) * Fintype.card (Path ν ν) * dimV ν * A * e * exp (Ω/2) =
        128 * (Fintype.card (Path ν ν) * dimV ν * A*e*exp (Ω/2)) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end PrimeFiltration.OneField
