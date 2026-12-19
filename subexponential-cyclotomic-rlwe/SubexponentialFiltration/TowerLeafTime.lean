import PrimeFiltration.TowerProgram

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField
open scoped ENNReal

/-- Time for a recursion with a more expensive deterministic leaf.
A root-to-leaf branch pays the leaf-dependent factor just once. -/
theorem towerSolves_leafFactor {stage : ℕ → Interface} [∀ j, InterfaceCode (stage j)]
    (program : TowerProgram stage) {cs H e V : ℕ} {stack : BinaryTree}
    (H0 : 0 < H) (Vone : 1 ≤ V)
    (correct : ∀ j, AllowedAnswers (stage j)) (length : ∀ j, (stage j).Query → ℕ)
    (valid : ∀ j, (stage j).Query → Prop)
    (bottom : ∀ q, valid 0 q →
      Solves (QL.gaussian cs) stack (InterfaceCode.q (S := stage 0) q)
        (program.bottom q) (correct 0 q) (V*(H*(length 0 q)^e) : ℕ))
    (body : ∀ j q, valid (j+1) q →
      SolvesOutside (QL.gaussian cs) (correct j) stack stack
        (InterfaceCode.q (S := stage (j+1)) q) (program.body j q)
        (correct (j+1) q) (H*(length (j+1) q)^e : ℕ))
    (reset : ∀ j q, valid (j+1) q →
      (program.body j q).Asks ((QL.gaussian cs).add (correct j)).ans
        (Sum.elim ⊤ (fun r => valid j r ∧ length j r ≤ H))) :
    ∀ j q, valid j q → ∀ B, 0 < B → length j q ≤ B →
      Solves (QL.gaussian cs) stack (InterfaceCode.q (S := stage j) q)
        (program.run j q) (correct j q) (V*periodTowerTime H e j B : ℕ) := by
  intro j
  induction j with
  | zero =>
    intro q v B _ len
    apply (bottom q v).mono
    exact Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len _)))
  | succ j ih =>
    intro q v B pos len
    let A := H*B^e
    have Apos : 0 < A := Nat.mul_pos H0 (Nat.pow_pos pos)
    have own := (body j q v).mono
      (show (↑(H*(length (j+1) q)^e) : ℝ≥0∞) ≤ (A : ℝ≥0∞) from
        Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left len _)))
    have joined := own.cut (T := (V*periodTowerTime H e j H : ℕ)) (Nat.cast_ne_zero.2 Apos.ne')
      (reset j q v) (fun r hr => ih r hr.1 H H0 hr.2)
    apply joined.mono
    rw [← Nat.cast_one (R := ℝ≥0∞),← Nat.cast_add,← Nat.cast_mul]
    apply Nat.cast_le.2
    simp only [periodTowerTime,A]
    rw [Nat.mul_left_comm V]
    exact Nat.mul_le_mul_left _ (by rw [Nat.mul_add, mul_one]; omega)

end SubexponentialFiltration
