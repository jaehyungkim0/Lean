import PrimeFiltration.PeriodTowerCompile
import PrimeFiltration.TowerCost

namespace PrimeFiltration.OneField

open QL
open scoped ENNReal

/-- The algorithm obtained by answering each lower-stage call recursively. -/
noncomputable def periodTowerRun : (k : ℕ) → (q : PeriodTowerQuery k) →
    Alg SamplingAndCoins (WrittenPlaneReply q.1.1)
  | 0, q => periodTowerCanonicalBase q
  | k+1, q => (periodTowerProperBody q).answer (periodTowerRun k)

theorem periodTowerRun_sure (cs : ℕ) (k : ℕ) (q : PeriodTowerQuery k) :
    (periodTowerRun k q).Sure (baseAns cs) (periodTowerCorrect k q) := by
  obtain ⟨power, size⟩ := periodTowerCorrect_uniform
  induction k with
  | zero =>
    exact fun a o => periodTowerCanonicalBase_sure q a (o.mono fun _ _ _ => trivial)
  | succ k ih =>
    exact (periodTowerProperBody_sure cs power q size).answer (fun r => ih r)

/-- A uniform local polynomial is evaluated on the original input once
and on the common reset cap at each stage of the recursive calls. -/
def periodTowerTime (H e : ℕ) : ℕ → ℕ → ℕ
  | 0, B => H * B^e
  | k+1, B => H * B^e * (1 + periodTowerTime H e k H)

theorem periodTowerTime_quadratic (s e k B : ℕ) (depth : k ≤ s) :
    periodTowerTime (2^s) e k B + 1 ≤ (B^e + 1) * 2^(s + (s*(e+1)+1)*s) :=
  PrimeFiltration.quadraticExponent (periodTowerTime (2^s) e) s e k B depth
    (fun _ => le_rfl) (fun _ _ => by rw [periodTowerTime,add_comm 1])

theorem periodTowerRun_solves {cs p H e : ℕ} {R : BinaryTree} (H0 : 0 < H)
    (bottom : ∀ q : PeriodTowerQuery 0, q.1.conductor = p →
      Solves (QL.gaussian cs) R (InterfaceCode.q (S := periodTowerSig 0) q)
        (periodTowerCanonicalBase q) (periodTowerCorrect 0 q) (H*(1+leafCount q.1)^e : ℕ))
    (above : ∀ k (q : PeriodTowerQuery (k+1)), q.1.conductor = p →
      SolvesOutside (QL.gaussian cs) (periodTowerCorrect k) R R
        (InterfaceCode.q (S := periodTowerSig (k+1)) q) (periodTowerProperBody q)
        (periodTowerCorrect (k+1) q) (H*(1+leafCount q.1)^e : ℕ))
    (reset : ∀ k (q : PeriodTowerQuery (k+1)), q.1.conductor = p →
      (periodTowerProperBody q).Asks ((QL.gaussian cs).add (periodTowerCorrect k)).ans
        (Sum.elim ⊤ fun r : PeriodTowerQuery k => r.1.conductor = p ∧ 1+leafCount r.1 ≤ H)) :
    ∀ k (q : PeriodTowerQuery k), q.1.conductor = p → ∀ B, 1+leafCount q.1 ≤ B →
      Solves (QL.gaussian cs) R (InterfaceCode.q (S := periodTowerSig k) q)
        (periodTowerRun k q) (periodTowerCorrect k q) (periodTowerTime H e k B : ℕ) := by
  intro k
  induction k with
  | zero =>
    intro q pEq B count
    have b := bottom q pEq
    exact b.mono (Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left count _)))
  | succ k ih =>
    intro q pEq B count
    let A := H * B^e
    have pos : 0 < A := Nat.mul_pos H0 (Nat.pow_pos (by omega))
    have out := (above k q pEq).mono (show (↑(H*(1+leafCount q.1)^e) : ℝ≥0∞) ≤ (A : ℝ≥0∞) from
      Nat.cast_le.2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left count _)))
    have e := out.cut (T := (periodTowerTime H e k H : ℕ)) (Nat.cast_ne_zero.2 pos.ne')
      (reset k q pEq) (fun r hr => ih r hr.1 H hr.2)
    simpa only [periodTowerRun,periodTowerTime,Nat.cast_mul,Nat.cast_add,Nat.cast_one,A] using e

/-- Because a call resets its encoded input length, the stack bound
adds the uniform local space cap once per level. -/
theorem periodTowerRun_thrifty {cs p H e : ℕ} {R : BinaryTree}
    (bottom : ∀ q : PeriodTowerQuery 0, q.1.conductor = p →
      Thrifty (baseAns cs) R (InterfaceCode.q (S := periodTowerSig 0) q)
        (periodTowerCanonicalBase q) (H*(1+leafCount q.1)^e))
    (above : ∀ k (q : PeriodTowerQuery (k+1)), q.1.conductor = p →
      ThriftyOutside (baseAns cs) (periodTowerCorrect k) R R
        (InterfaceCode.q (S := periodTowerSig (k+1)) q) (periodTowerProperBody q)
        (H*(1+leafCount q.1)^e))
    (reset : ∀ k (q : PeriodTowerQuery (k+1)), q.1.conductor = p →
      (periodTowerProperBody q).Asks ((QL.gaussian cs).add (periodTowerCorrect k)).ans
        (Sum.elim ⊤ fun r : PeriodTowerQuery k => r.1.conductor = p ∧ 1+leafCount r.1 ≤ H)) :
    ∀ k (q : PeriodTowerQuery k), q.1.conductor = p → ∀ B, 1+leafCount q.1 ≤ B → H ≤ B →
      Thrifty (baseAns cs) R (InterfaceCode.q (S := periodTowerSig k) q)
        (periodTowerRun k q) ((k+1)*(H*B^e)) := by
  intro k
  induction k with
  | zero =>
    intro q eq B short _
    exact (bottom q eq).mono (by simpa only [Nat.zero_add,one_mul] using
      (Nat.mul_le_mul_left H (Nat.pow_le_pow_left short e)))
  | succ k ih =>
    intro q eq B short hB
    have own := (above k q eq).mono ((Nat.mul_le_mul_left H (Nat.pow_le_pow_left short e)))
    have stack := own (periodTowerRun k) ((k+1)*(H*B^e)) fun r reached => by
      have allowed := reset k q eq (.inr r) reached
      exact ⟨periodTowerRun_sure cs k r,ih r allowed.1 B (allowed.2.trans hB) hB⟩
    simpa only [periodTowerRun,Nat.succ_mul] using stack

end PrimeFiltration.OneField
