import SubexponentialFiltration.CalibratedAscent
import SubexponentialFiltration.ValueCertificate
import SubexponentialFiltration.ValueSchedule

namespace SubexponentialFiltration

open QL QL.P01 Shape PrimeFiltration OneField Module NumberField
open scoped ENNReal

/-- Read the last even-degree row of an ascending run. Its proof of
majorization certifies the probe even at cutoffs below the true value. -/
noncomputable def readValueTensor {S : Interface} {n : ℕ} (J : ℕ)
    (trial : Alg S (Option (BinaryRows n))) : Alg S (Option (StoredRow n (2*J))) :=
  trial.bind fun out => Alg.step [] (out.map (fun rows => binaryRowRead rows (2*J)))

set_option maxHeartbeats 1100000 in
theorem readValueTensor_certifies {S : Interface} {n J : ℕ}
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (U : LatData F (Fin 2)) {X : ℚ} (hX : 1 ≤ X)
    (hJ : 0 < J) {scales : ℕ → ℚ}
    (trial : Alg S (Option (BinaryRows n))) (ans : AllowedAnswers S) (laws : Laws S)
    (sound : trial.Sure ans (fun out => ∀ rows ∈ out, AscendingRows θ U X scales (J+1) rows))
    (precision : Real.log (scales J : ℝ)/(2*((2*J : ℕ) : ℝ)) ≤ 1/(128*n)) :
    let run := readValueTensor J trial
    run.Sure ans (fun out => ∀ _ ∈ out, ∀ W : U.lat.Saturated, moduleRank W.1 = 1 →
      U.lat.metric.degree W.1 ≤ Real.log (X : ℝ)/2 + 1/(128*n)) ∧
    run.prob laws (· = none) = trial.prob laws (· = none) := by
  intro run
  constructor
  · unfold run readValueTensor
    refine Alg.Sure.bind (R := fun out : Option (StoredRow n (2*J)) => ∀ _ ∈ out,
      ∀ W : U.lat.Saturated, moduleRank W.1 = 1 →
        U.lat.metric.degree W.1 ≤ Real.log (X : ℝ)/2 + 1/(128*n)) sound ?_
    intro out h
    apply Alg.Sure.step
    cases out with
    | none => simp
    | some rows =>
      intro a haa W rank
      have eq : binaryRowRead rows (2*J) = a := by simpa using haa
      subst a
      have a := h rows rfl J (Nat.lt_succ_self J)
      exact (planeValueCertificate θ U (by omega : 0 < 2*J) _ hX a.1 a.2 W rank).trans
        (by gcongr)
  · unfold run readValueTensor
    rw [Alg.prob_bind_step]
    simp only [Option.map_eq_none_iff]

end SubexponentialFiltration
