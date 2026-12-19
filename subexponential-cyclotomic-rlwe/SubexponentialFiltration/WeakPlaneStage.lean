import SubexponentialFiltration.BinaryImprove
import SubexponentialFiltration.DescentCalibration
import SubexponentialFiltration.GeneralFormCheck
import SubexponentialFiltration.RetryBudget
import SubexponentialFiltration.UniformImprovement
import SubexponentialFiltration.WrittenSeed

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

/-- Test a returned form before promoting a success, at either end of
a weak-plane improvement. -/
noncomputable def guardGeneralForm {S : Interface} {n : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n 2) (A X : ℚ)
    (H : Option (WrittenPlaneForm n)) : Alg S (Option (WrittenPlaneForm n)) := by
  classical
  exact Alg.step [] (H.filter fun h => decide (generalFormAccept T x A X h))

theorem guardGeneralForm_sound {S : Interface} {n : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n 2) (A X : ℚ)
    (H : Option (WrittenPlaneForm n)) (ans : AllowedAnswers S) :
    (guardGeneralForm (S := S) T x A X H).Sure ans
      (fun o => ∀ f ∈ o, f ∈ H ∧ generalFormAccept T x A X f) := by
  classical
  unfold guardGeneralForm
  apply Alg.Sure.step
  intro a mem
  exact (Option.mem_filter_iff.mp mem).imp_right of_decide_eq_true

theorem guardGeneralForm_prob {S : Interface} {n : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n 2) (A X : ℚ)
    (trial : Alg S (Option (WrittenPlaneForm n))) (laws : Laws S)
    (valid : ∀ H, trial.Out laws.ans (some H) → generalFormAccept T x A X H) :
    (trial.bind (guardGeneralForm T x A X)).prob laws (· = none) ≤ trial.prob laws (· = none) := by
  classical
  unfold guardGeneralForm
  rw [Alg.prob_bind_step]
  apply Alg.prob_mono (ans := laws.ans)
  rintro (_ | H) out fail
  · rfl
  · simp [valid H out] at fail

/-- One finite stage of the promised-form recursion. The old routine is
queried on the original request for the starting row. During ascent it
receives the independently rounded free-plane requests. The two
quality parameters are tested in the input basis. -/
noncomputable def weakPlaneStage [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m J A R : ℕ) [NeZero m] (nextA : ℚ)
    (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (req : GeneralPlaneRequest (n+1)) :
    Alg (PlaneBodySig (n+1)) (Option (WrittenPlaneForm (n+1))) :=
  let x := req.1
  let X := req.2
  let seedTrial := (Alg.ask (S := PlaneBodySig (n+1)) (.inr req)).bind
    (guardGeneralForm T x (A : ℚ) X)
  (Alg.tries (binaryAttempts J) seedTrial).andThen fun H =>
    let seed := writtenPlaneSeed x H (2*A*X)
    ((binaryImprove m J A R 18 (binaryAttempts J) D₀ T one x X seed).subst
      (liftShearCall T one)).bind (guardGeneralForm T x nextA X)

theorem weakPlaneStage_sound [Part3.Apps] [Pow2Rule] {n N : ℕ} (m J A R : ℕ)
    [NeZero m] (nextA : ℚ) (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (req : GeneralPlaneRequest (n+1)) (answers : AllowedAnswers (PlaneBodySig (n+1))) :
    (weakPlaneStage m J A R nextA D₀ T one req).Sure answers
      (fun out => ∀ h ∈ out, generalFormAccept T req.1 nextA req.2 h) := by
  intro out trace h mem
  have e : out = some h := mem
  subst out
  unfold weakPlaneStage at trace
  obtain ⟨base,_,fin⟩ := Alg.out_andThen.mp trace
  obtain ⟨out,_,verified⟩ := Alg.out_bind.mp fin
  exact ((guardGeneralForm_sound T req.1 nextA req.2 out answers) _ verified h rfl).2

end SubexponentialFiltration
