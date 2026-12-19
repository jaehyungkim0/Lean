import PrimeFiltration.PeriodProjectionPrecision

namespace PrimeFiltration.TablePrecision

open QL QL.Descent Module NumberField Matrix Finset OneField

private def coefficientMagnitude {n : ℕ} (a : Fin n → ℚ) : ℕ :=
  ∑ j, (a j).num.natAbs

private theorem coefficientMagnitude_bound {n : ℕ} (a : Fin n → ℚ) :
    (∑ j, |(a j : ℝ)|) ≤ coefficientMagnitude a := by
  simp only [coefficientMagnitude, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  let x := a j
  change |(x : ℝ)| ≤ (x.num.natAbs : ℝ)
  conv_lhs => rw [← x.num_div_den]
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (x.den : ℝ) from Nat.cast_nonneg _), ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact div_le_self (by positivity) (by exact_mod_cast x.den_pos)

theorem exactPlaceMagnitude {E : Type} [Field E] [Algebra ℚ E] {n : ℕ}
    (θ : Basis (Fin n) ℚ E) (v : Place E) (p : ℕ)
    (bounded : ∀ j, |v (θ j)| ≤ (p : ℝ)) (a : Fin n → ℚ) :
    |v (θ.equivFun.symm a)| ≤ (p : ℝ) * ∑ j, |(a j : ℝ)| := by
  have eq : v (θ.equivFun.symm a) = ∑ j, (a j : ℝ) * v (θ j) := by
    simp [Basis.equivFun_symm_apply, Algebra.smul_def]
  rw [eq, Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm (p : ℝ)]
  exact mul_le_mul_of_nonneg_left (bounded j) (abs_nonneg _)

theorem weightedCoefficient_le {n r : ℕ} (p : ℕ) (factors : List (PeriodFactor n r))
    (l : Fin factors.length) :
    ((p : ℝ) * ∑ i, |((factors.get l).1 i : ℝ)| ≤ factorMagnitude p factors) ∧
    ∀ j, (p : ℝ) * ∑ i, |((factors.get l).2 j i : ℝ)| ≤ factorMagnitude p factors := by
  let term (l : Fin factors.length) :=
    coefficientMagnitude (factors.get l).1 + ∑ j, coefficientMagnitude ((factors.get l).2 j)
  have entry : term l ≤ ∑ x, term x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l)
  have bound (a : Fin n → ℚ) (ha : coefficientMagnitude a ≤ term l) :
      (p : ℝ) * ∑ i, |(a i : ℝ)| ≤ factorMagnitude p factors := by
    have natBound : p * coefficientMagnitude a ≤ factorMagnitude p factors :=
      (Nat.mul_le_mul_left p (ha.trans entry)).trans (Nat.le_add_left _ _)
    exact (mul_le_mul_of_nonneg_left (coefficientMagnitude_bound a) (by positivity)).trans
      (by exact_mod_cast natBound)
  refine ⟨bound _ (Nat.le_add_right _ _), fun j => bound _ ?_⟩
  have row : coefficientMagnitude ((factors.get l).2 j) ≤
      ∑ k, coefficientMagnitude ((factors.get l).2 k) :=
    Finset.single_le_sum (f := fun k => coefficientMagnitude ((factors.get l).2 k))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
  exact row.trans (Nat.le_add_left _ _)

theorem smallDyadic (q C : ℕ) (hC : 1 ≤ C) :
    (8 : ℝ) * (C : ℝ)^2 * (2⁻¹ : ℝ)^(factorPrecision q C) ≤ (2⁻¹ : ℝ)^q := by
  have pos : 8 * C^2 ≠ 0 := by positivity
  have natBound : 8 * C^2 ≤ 2^((8 * C^2).log2 + 1) :=
    ((Nat.log2_lt pos).1 (Nat.lt_succ_self _)).le
  have bound : (8 : ℝ) * (C : ℝ)^2 ≤ 2^((8 * C^2).log2 + 1) := by exact_mod_cast natBound
  rw [factorPrecision, Nat.add_assoc, pow_add, ← mul_assoc, mul_comm ((8 : ℝ) * (C : ℝ)^2)]
  rw [mul_assoc]
  have cancel : (8 : ℝ) * (C : ℝ)^2 * (2⁻¹ : ℝ)^((8 * C^2).log2 + 1) ≤ 1 := by
    rw [inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
    exact bound
  exact (mul_le_mul_of_nonneg_left cancel (by positivity)).trans_eq (mul_one _)

end PrimeFiltration.TablePrecision
