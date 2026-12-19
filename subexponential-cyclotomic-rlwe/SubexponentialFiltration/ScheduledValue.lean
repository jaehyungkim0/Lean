import SubexponentialFiltration.ValueGrid
import SubexponentialFiltration.ClosedValueProbe
import SubexponentialFiltration.UniformValue
import SubexponentialFiltration.ValueHorizon

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

noncomputable def valueDegreeExponent : ℕ := Classical.choose uniformValue_parameters

noncomputable def scheduledValue [Part3.Apps] [Pow2Rule] {n N₀ : ℕ}
    (N m k : ℕ) [NeZero m] (D₀ : Matrix (Fin N₀) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) : Alg SamplingAndCoins (Option ℚ) :=
  let d := valueDegreeExponent
  let J := valueLastIndex N d
  let j₀ := valueSwitchIndex N d
  let A := scheduledPlaneFactor N (n+1) m k
  planeValueGrid (n+1) (valueHorizon T x) fun X =>
    closedValueProbe m J A j₀ D₀ T one x X (scheduledPlane N m k D₀ T one)

set_option maxHeartbeats 3600000 in
theorem scheduledValue_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [SphereFacts]
    {N n m k : ℕ} [NeZero m] (hN : 2 ≤ N) (hn : n+1 ≤ N) (hm : m ≤ 2*N^2)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (degree : U.lat.deg ≤ 0) :
    let run := scheduledValue N m k D₀ T one x
    let u := planeMaximum U.lat
    run.Sure gauss.ans (fun out => ∀ q ∈ out, 0 < q ∧ u ≤ Real.log (q : ℝ)/2) ∧
      run.prob gauss (fun out => ¬ ∃ q ∈ out, CertifiedValue (n+1) u q) ≤ 1/4 := by
  intro run u
  let call := scheduledPlane N m k D₀ T one
  let A := scheduledPlaneFactor N (n+1) m k
  let d := valueDegreeExponent
  let J := valueLastIndex N d
  let j₀ := valueSwitchIndex N d
  have hp : 1 ≤ A := by
    dsimp [A,scheduledPlaneFactor,weakQualityAt]
    have h (p : ℕ) : 0 < (2 : ℕ)^p := by positivity
    exact h _
  obtain ⟨s1,sJ,_,grow,large,head⟩ := (Classical.choose_spec uniformValue_parameters).2
    (A := A) hN (Nat.succ_pos n) hn (NeZero.pos m) hm hp (scheduledPlaneFactor_bound hN)
  have proof (X : ℚ) (hX : 1 ≤ X) :=
    closedValueProbe_spec root B hB D₀ cols short hT one hOne U x hx v₀ (s1.trans sJ) s1 sJ hp
      (scheduledPlaneFactor_pow N (n+1) m k) degree call
      (fun q o trace => scheduledPlane_sound N m k D₀ T one q o (trace.mono (fun _ _ _ => trivial)))
      (fun W y hy Y hY deg prom =>
        scheduledPlane_probability (k := k) hN hn hm root B hB D₀ cols short hT one hOne v₀ W y hy hY deg prom)
      (scheduledPlane_events N m k D₀ T one) grow large head X hX
  have u0 := (planeMaximum_spec U.lat degree).1
  have bound := valueHorizon_correct hT B hB x U hx v₀ (Nat.succ_pos n) degree
  have grid (j : ℕ) : 1 ≤ valueGrid (n+1) j := by
    unfold valueGrid
    exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  exact planeValueGrid_spec (L := gauss) (Nat.succ_pos n) u0 bound
    (fun X => closedValueProbe m J A j₀ D₀ T one x X call) (ε := 1/4) (by
      intro j _ a trace
      exact (proof (valueGrid (n+1) j) (grid j)).1 _ (trace.mono (fun _ _ _ => trivial)) a rfl)
    (fun j _ le => (proof (valueGrid (n+1) j) (grid j)).2 le)

end SubexponentialFiltration
