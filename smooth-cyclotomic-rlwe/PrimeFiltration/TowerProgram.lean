import PrimeFiltration.PeriodTowerSamplingBounds

namespace PrimeFiltration

open QL OneField
open scoped ENNReal

/-- A tower body uses sampling and can ask the next lower stage for an answer.
Each stage can use its own written query type and correctness predicate. -/
structure TowerProgram (stage : ℕ → Interface) where
  bottom : (q : (stage 0).Query) → Alg SamplingAndCoins ((stage 0).Answer q)
  body : (j : ℕ) → (q : (stage (j+1)).Query) →
    Alg (SamplingAndCoins ⊞ stage j) ((stage (j+1)).Answer q)

namespace TowerProgram

variable {stage : ℕ → Interface}

/-- Replace every lower-stage call by the recursively constructed algorithm. -/
noncomputable def run (program : TowerProgram stage) :
    (j : ℕ) → (q : (stage j).Query) → Alg SamplingAndCoins ((stage j).Answer q)
  | 0, q => program.bottom q
  | j+1, q => (program.body j q).answer (run program j)

theorem sure (program : TowerProgram stage) (ans : AllowedAnswers SamplingAndCoins)
    (correct : ∀ j, AllowedAnswers (stage j))
    (bottom : ∀ q, (program.bottom q).Sure ans (correct 0 q))
    (body : ∀ j q, (program.body j q).Sure (ans.add (correct j)) (correct (j+1) q)) :
    ∀ j q, (program.run j q).Sure ans (correct j q) := by
  intro j
  induction j with
  | zero => exact bottom
  | succ j ih => exact fun q => (body j q).answer ih

/-- Uniform local time and a length reset give the tower time recurrence.
The exponent on the original written length is the local exponent. -/
theorem solves (program : TowerProgram stage) [∀ j, InterfaceCode (stage j)]
    {cs H e : ℕ} {stack : BinaryTree} (H0 : 0 < H)
    (correct : ∀ j, AllowedAnswers (stage j)) (length : ∀ j, (stage j).Query → ℕ)
    (valid : ∀ j, (stage j).Query → Prop)
    (bottom : ∀ q, valid 0 q →
      Solves (QL.gaussian cs) stack (InterfaceCode.q (S := stage 0) q)
        (program.bottom q) (correct 0 q) (H*(length 0 q)^e : ℕ))
    (body : ∀ j q, valid (j+1) q →
      SolvesOutside (QL.gaussian cs) (correct j) stack stack
        (InterfaceCode.q (S := stage (j+1)) q) (program.body j q)
        (correct (j+1) q) (H*(length (j+1) q)^e : ℕ))
    (reset : ∀ j q, valid (j+1) q →
      (program.body j q).Asks ((QL.gaussian cs).add (correct j)).ans
        (Sum.elim ⊤ (fun r => valid j r ∧ length j r ≤ H))) :
    ∀ j q, valid j q → ∀ B, 0 < B → length j q ≤ B →
      Solves (QL.gaussian cs) stack (InterfaceCode.q (S := stage j) q)
        (program.run j q) (correct j q) (periodTowerTime H e j B : ℕ) := by
  intro j
  induction j with
  | zero =>
    intro q v B _ size
    exact (bottom q v).mono (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)))
  | succ j ih =>
    intro q v B pos size
    let A := H * B^e
    have Apos : 0 < A := Nat.mul_pos H0 (Nat.pow_pos pos)
    have own := (body j q v).mono (show (↑(H*(length (j+1) q)^e) : ℝ≥0∞) ≤ (A : ℝ≥0∞) from
      Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _)))
    have combined := own.cut (T := (periodTowerTime H e j H : ℕ)) (Nat.cast_ne_zero.2 Apos.ne')
      (reset j q v) (fun r hr => ih r hr.1 H H0 hr.2)
    simpa only [run, periodTowerTime, Nat.cast_mul, Nat.cast_add, Nat.cast_one, A] using combined

/-- Each recursive call adds one local stack bound. The length reset
makes that bound uniform across the lower stages. -/
theorem thrifty (program : TowerProgram stage) [∀ j, InterfaceCode (stage j)]
    {cs H e : ℕ} {stack : BinaryTree}
    (correct : ∀ j, AllowedAnswers (stage j)) (length : ∀ j, (stage j).Query → ℕ)
    (valid : ∀ j, (stage j).Query → Prop)
    (sound : ∀ j q, (program.run j q).Sure (baseAns cs) (correct j q))
    (bottom : ∀ q, valid 0 q →
      Thrifty (baseAns cs) stack (InterfaceCode.q (S := stage 0) q)
        (program.bottom q) (H*(length 0 q)^e))
    (body : ∀ j q, valid (j+1) q →
      ThriftyOutside (baseAns cs) (correct j) stack stack (InterfaceCode.q (S := stage (j+1)) q)
        (program.body j q) (H*(length (j+1) q)^e))
    (reset : ∀ j q, valid (j+1) q →
      (program.body j q).Asks ((QL.gaussian cs).add (correct j)).ans
        (Sum.elim ⊤ (fun r => valid j r ∧ length j r ≤ H))) :
    ∀ j q, valid j q → ∀ B, length j q ≤ B → H ≤ B →
      Thrifty (baseAns cs) stack (InterfaceCode.q (S := stage j) q)
        (program.run j q) ((j+1)*(H*B^e)) := by
  intro j
  induction j with
  | zero =>
    intro q v B small _
    exact (bottom q v).mono (by simpa only [Nat.zero_add, one_mul] using
      (Nat.mul_le_mul_left H (Nat.pow_le_pow_left small e)))
  | succ j ih =>
    intro q v B small hB
    have own := (body j q v).mono (Nat.mul_le_mul_left H (Nat.pow_le_pow_left small e))
    have joined := own (program.run j) ((j+1)*(H*B^e)) fun r reached => by
      have allowed := reset j q v (.inr r) reached
      exact ⟨sound j r, ih r allowed.1 B (allowed.2.trans hB) hB⟩
    simpa only [run, Nat.succ_mul] using joined

/-- Substituting the child programs preserves the dimension and encoded
length bounds of each Gaussian or coin request. -/
theorem sampling (program : TowerProgram stage) [∀ j, InterfaceCode (stage j)] {cs H e : ℕ}
    (correct : ∀ j, AllowedAnswers (stage j)) (length : ∀ j, (stage j).Query → ℕ)
    (valid : ∀ j, (stage j).Query → Prop)
    (sound : ∀ j q, (program.run j q).Sure (baseAns cs) (correct j q))
    (bottom : ∀ q, valid 0 q →
      (program.bottom q).Asks (baseAns cs)
        (fun r => OnInstance H r ∧ (InterfaceCode.q (S := SamplingAndCoins) r).size ≤ H*(length 0 q)^e))
    (body : ∀ j q, valid (j+1) q →
      (program.body j q).Asks ((QL.gaussian cs).add (correct j)).ans
        (Sum.elim
          (fun r => OnInstance H r ∧ (InterfaceCode.q (S := SamplingAndCoins) r).size ≤ H*(length (j+1) q)^e)
          (fun r => valid j r ∧ length j r ≤ H))) :
    ∀ j q, valid j q → ∀ B, length j q ≤ B → H ≤ B →
      (program.run j q).Asks (baseAns cs)
        (fun r => OnInstance H r ∧ (InterfaceCode.q (S := SamplingAndCoins) r).size ≤ H*B^e) := by
  intro j
  induction j with
  | zero =>
    intro q v B small _
    exact (bottom q v).mono fun r checked =>
      ⟨checked.1, checked.2.trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left small e))⟩
  | succ j ih =>
    intro q v B small hB
    have calls := body j q v
    exact Alg.Asks.answer_asked (t := program.body j q) (h := program.run j)
      (fun r _ => sound j r)
      (fun r o => let checked := calls (.inl r) o
        ⟨checked.1, checked.2.trans (Nat.mul_le_mul_left H (Nat.pow_le_pow_left small e))⟩)
      (fun r o => let checked := calls (.inr r) o
        ih r checked.1 B (checked.2.trans hB) hB)

end TowerProgram
end PrimeFiltration
