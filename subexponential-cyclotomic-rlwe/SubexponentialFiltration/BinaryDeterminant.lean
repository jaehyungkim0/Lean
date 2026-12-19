import SubexponentialFiltration.BinaryProducts
import PrimeFiltration.SmoothTotientSchedulerDeterminant

namespace SubexponentialFiltration

open QL QL.P01 Shape Matrix NumberField PrimeFiltration OneField RankOne
open scoped ENNReal

/-- Compute and encode the majorizing form on the full determinant power
of a binary lattice by descending on its rank-one presentation. -/
noncomputable def binaryDeterminant {n : ℕ} (p : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) (k : ℕ) :
    Alg SamplingAndCoins (Option (WrittenNormalizedMajorant (n+1) (writtenShapeRank (k • ω 2 2)))) :=
  (smoothDeterminantDescent p T one x k).bind fun a =>
    .step [] (a.map (tableSchedulerDeterminantEntry T one x k))

set_option maxHeartbeats 1800000 in
theorem binaryDeterminant_spec
    {p n : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Module.Basis (Fin (n+1)) ℚ F}
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ p) (B₀ : Module.Basis (Fin (n+1)) ℤ (𝓞 F))
    (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (k : ℕ) (answers : AllowedAnswers SamplingAndCoins) :
    let run := binaryDeterminant p T one x k
    run.Abides answers (OnInstance (n+1)) (fun out => ∀ a ∈ out,
      let A := (decodeWeylMajorant θ ⟨k • ω 2 2,a⟩).2
      (U.weylN (k • ω 2 2)).IsMajorized A ∧
      A.logBound ≤ 2*(k*U.lat.deg) + 1 +
        2*Real.log (320*(((n+1)*p : ℕ) : ℝ)*(n+1 : ℕ)*√(periodRootLog (n+1) : ℝ))) ∧
    run.prob gauss (· = none) ≤ 1/2 := by
  intro run
  let ν := k • ω 2 2
  let e := (uniformDeterminantCoordinate 2 k).symm
  let S := reindexNLat (U.weylN ν) e
  obtain ⟨spec, fail⟩ := smoothDeterminantDescent_spec root B₀ hB₀ hT one hOne v₀ x U hx (by decide) k answers
  constructor
  · unfold run binaryDeterminant
    apply spec.bind
    intro out good
    apply Alg.Abides.step
    intro b hb
    cases out with
    | none => simp at hb
    | some a =>
      have hb' : tableSchedulerDeterminantEntry T one x k a = b := by simpa using hb
      subst b
      obtain ⟨pos, line, major, log⟩ := good a rfl
      let h := (writtenDeterminantUniform T x).2 0 0
      let q := tablePowerMajorizedTriple T one h k a
      let dec := (decodeWeylMajorant θ ⟨ν,tableSchedulerDeterminantEntry T one x k a⟩).2
      have entry : reindexMForm dec e =
          (⟨formMatrix (θ.equivFun.symm q.1), formMatrix (θ.equivFun.symm q.2.1), q.2.2⟩ :
            MForm F (Fin 1)) := rfl
      have sat : S.toHermitianLattice = powerLine (∏ j, U.ideal j) (θ.equivFun.symm h) pos k := line
      have quality := tablePowerMajorized_isMajorized hT one hOne (∏ j, U.ideal j) h pos k S sat a major
      exact ⟨reindexNLat_isMajorized_reflect (U.weylN ν) e dec (entry.symm ▸ quality), log⟩
  · unfold run binaryDeterminant
    rw [Alg.prob_bind_step]
    simpa using fail

end SubexponentialFiltration
