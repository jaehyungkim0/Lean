import SubexponentialFiltration.BinaryAscent
import PrimeFiltration.TableImprovementNormalize
import QL.Text.Alg.Loops.Attempts

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

abbrev NormalizedRow (n : ℕ) (ν : Shape 2) :=
  WrittenNormalizedMajorant n (writtenShapeRank ν)

/-- Reset a majorant to a dyadic coefficient grid while using exactly
the scale requested by the tensor schedule. -/
noncomputable def binaryNormalize {n : ℕ} (m : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2) (ν : Shape 2)
    (target : ℚ) (raw : NormalizedRow n ν) : NormalizedRow n ν :=
  tableImprovementNormalize (n*m) T (tableWrittenWeylMetric T one x.2 ν (Enumeration.equiv (SST ν))) target raw

theorem binaryNormalize_spec {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {n m : ℕ} {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (short : ∀ v : Place F, ∑ i, |v (θ i)| ≤ ((n*m : ℕ) : ℝ))
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (ν : Shape 2) (target : ℚ) (raw : NormalizedRow n ν)
    (safe : 4*raw.2.2 ≤ target)
    (good : (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,raw⟩).2) :
    let out := binaryNormalize m T one x ν target raw
    (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,out⟩).2 ∧ out.2.2 = target := by
  intro out
  let e := Enumeration.equiv (SST ν)
  let H := tableWrittenWeylMetric T one x.2 ν e
  have metric : decodeTableauForm θ e H = (U.weylN ν).T := by
    apply decodeTableauForm_of_matrix θ e
    have write := tableWrittenWeylMetric_eq hT one hOne x.2 ν e
    rw [primePowerLatDataMetric_eq x U hx v₀] at write
    exact write
  exact ⟨tableImprovementNormalize_spec short hT e (U.weylN ν) H raw.1 raw.2.1 metric raw.2.2 target safe good,rfl⟩

/-- The check is exact in the rational encoding. No majorant whose bound
exceeds the scheduled scale is written into the table. -/
noncomputable def binaryNormalizeAttempt {S : Interface} {n : ℕ} (m : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2) (ν : Shape 2)
    (target : ℚ) (trial : Alg S (Option (NormalizedRow n ν))) : Alg S (Option (NormalizedRow n ν)) :=
  trial.bind fun a => Alg.step [] (a.bind fun raw =>
    if 4*raw.2.2 ≤ target then some (binaryNormalize m T one x ν target raw) else none)

/-- An inserted row has an actual successful pre-reset output and passed
the exact scale guard. -/
theorem binaryNormalizeAttempt_preimage {S : Interface} {n : ℕ} (m : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2) (ν : Shape 2)
    (target : ℚ) (trial : Alg S (Option (NormalizedRow n ν))) (ans : AllowedAnswers S)
    {entry : NormalizedRow n ν}
    (out : (binaryNormalizeAttempt m T one x ν target trial).Out ans (some entry)) :
    ∃ raw, trial.Out ans (some raw) ∧ 4*raw.2.2 ≤ target ∧ entry = binaryNormalize m T one x ν target raw := by
  obtain ⟨o,ho,done⟩ := Alg.out_bind.mp out
  have result := Alg.out_step.mp done
  cases o with
  | none => contradiction
  | some raw =>
    by_cases safe : 4*raw.2.2 ≤ target
    · exact ⟨raw,ho,safe,by simpa only [Option.bind_some,ite_eq_left safe,Option.some.injEq] using result⟩
    · simp [safe] at result

theorem binaryNormalizeAttempt_sound {S : Interface} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {n m : ℕ} {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (short : ∀ v : Place F, ∑ i, |v (θ i)| ≤ ((n*m : ℕ) : ℝ))
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (ν : Shape 2) (target : ℚ) (trial : Alg S (Option (NormalizedRow n ν))) (ans : AllowedAnswers S)
    (sound : trial.Sure ans (fun a => ∀ raw ∈ a, (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,raw⟩).2)) :
    (binaryNormalizeAttempt m T one x ν target trial).Sure ans (fun a => ∀ c ∈ a,
      (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,c⟩).2 ∧ c.2.2 = target) := by
  unfold binaryNormalizeAttempt
  exact sound.bind fun a h => Alg.Sure.step (by
    cases a with
    | none => simp
    | some raw =>
      intro c mem
      simp only [Option.bind_some] at mem
      split at mem
      · rename_i safe
        have eq : binaryNormalize m T one x ν target raw = c := by simpa using mem
        subst c
        exact binaryNormalize_spec hT one hOne short x U hx v₀ ν target raw safe (h raw rfl)
      · contradiction)

theorem binaryNormalizeAttempt_prob {S : Interface} {n m : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2) (ν : Shape 2)
    (target : ℚ) (trial : Alg S (Option (NormalizedRow n ν))) (laws : Laws S)
    (safe : ∀ raw, trial.Out laws.ans (some raw) → 4*raw.2.2 ≤ target) :
    (binaryNormalizeAttempt m T one x ν target trial).prob laws (· = none) ≤ trial.prob laws (· = none) := by
  unfold binaryNormalizeAttempt
  rw [Alg.prob_bind_step]
  apply Alg.prob_mono (ans := laws.ans)
  rintro (_ | raw) o h
  · rfl
  · simp [safe raw o] at h

end SubexponentialFiltration
