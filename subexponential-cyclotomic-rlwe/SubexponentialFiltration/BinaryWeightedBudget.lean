import SubexponentialFiltration.BinaryProducts
import SubexponentialFiltration.BinarySchedule

namespace SubexponentialFiltration

open QL QL.P01 Shape Square Real Matrix NumberField PrimeFiltration OneField

theorem binaryAscendComponent_scale {n m : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (a : Alpha binaryInterior m) :
    (binaryAscendComponent T one row det a).2.2 = (row (m-a.size)).2.2^2*(det a.size).2.2 := by
  simp [binaryAscendComponent, tableWeylMajorantProduct, binaryAscendFactors, pow_two, mul_assoc]

/-- The actual encoded binary component scales satisfy the quadrics'
weighted bound with an inverse tensor degree. The determinant scale
contributes once, uniformly in its order. -/
theorem binaryWeightedBudget [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {n N : ℕ} (hN : 1 ≤ N) {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] (U : LatData F (Fin 2))
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    {j A : ℕ} (hj : 2 ≤ j) {r : ℕ → ℚ}
    {X : ℝ} (hX : 1 ≤ X) {B : ℝ} (hB : 0 ≤ B)
    (base : 1+1/(200*(N : ℝ)) ≤ 4*(A : ℝ)^2)
    (rates : ∀ k ≥ 2, 1+1/(200*(N : ℝ)) ≤ (r k : ℝ))
    (rowCap : ∀ k < j, 0 ≤ ((row (2*k)).2.2 : ℝ) ∧
      ((row (2*k)).2.2 : ℝ) ≤ X^(2*k)*binarySchedule A r k)
    (detCap : ∀ k ≤ 2*j, ((det k).2.2 : ℝ) ≤ B^2) :
    let C := calculus U binaryInterior j
    ∑ a with a ≠ ⊥, (C.w a : ℝ) * √((binaryAscendComponent T one row det a.1).2.2 : ℝ) ≤
      (4608*Real.exp 3*(800*(N : ℝ))^5) * (B*(X^(2*j)*binarySchedule A r (j-1))) / (2*j) := by
  intro C
  have nR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have last0 : (0 : ℝ) ≤ binarySchedule A r (j-1) := by
    have h := (rowCap (j-1) (by omega)).1.trans (rowCap (j-1) (by omega)).2
    exact nonneg_of_mul_nonneg_right h (by positivity)
  refine binaryWeightedComponentSum U hj (fun a => (binaryAscendComponent T one row det a.1).2.2)
    (show 0 ≤ B*(X^(2*j)*binarySchedule A r (j-1)) by positivity)
    (show 1 ≤ 800*(N : ℝ) by linarith) ?_
  intro a ne
  have ha : 2 ≤ a.1.size := by
    by_contra! lt
    exact ne ((valid_calculus U binaryInterior j hj).size_lt_two a |>.1 lt)
  have am := binaryShape_size_le a.1
  obtain ⟨t, ht⟩ := a.2
  let k := j-t
  have kl : k < j := by dsimp [k]; omega
  have index : 2*j-a.1.size = 2*k := by dsimp [k]; omega
  rw [binaryAscendComponent_scale, index]
  push_cast
  have sq : (0 : ℝ) ≤ ((row (2*k)).2.2 : ℝ)^2 := sq_nonneg _
  rw [Real.sqrt_mul sq, Real.sqrt_sq (rowCap k kl).1]
  have detHi : √((det a.1.size).2.2 : ℝ) ≤ B := by
    exact (Real.sqrt_le_sqrt (detCap _ am)).trans_eq (Real.sqrt_sq hB)
  have decay := binarySchedule_decay hN base rates (show k ≤ j-1 by omega)
  have expEq : -(((j-1-k : ℕ) : ℝ))/(400*(N : ℝ)) = -(((a.1.size : ℝ)-2)/(800*(N : ℝ))) := by
    have hjk : (2 : ℕ)*(j-1-k) = a.1.size-2 := by dsimp [k]; omega
    have h : (2 : ℝ)*((j-1-k : ℕ) : ℝ) = (a.1.size : ℝ)-2 := by
      exact_mod_cast hjk
    rw [← h]
    ring
  rw [expEq] at decay
  have k0 : (0 : ℝ) ≤ binarySchedule A r k :=
    nonneg_of_mul_nonneg_right ((rowCap k kl).1.trans (rowCap k kl).2) (by positivity)
  calc
    _ ≤ (X^(2*k)*binarySchedule A r k)*B :=
      mul_le_mul (rowCap k kl).2 detHi (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (X^(2*j)*((binarySchedule A r (j-1) : ℝ) *
          Real.exp (-(((a.1.size : ℝ)-2)/(800*(N : ℝ))))))*B := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hX (by omega)) decay k0 (by positivity)) hB
    _ = _ := by ring

end SubexponentialFiltration
