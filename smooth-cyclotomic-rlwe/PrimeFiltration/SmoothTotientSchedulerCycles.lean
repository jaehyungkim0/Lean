import PrimeFiltration.SmoothTotientSchedulerDeterminantTable
import PrimeFiltration.SmoothTotientSchedulerRoot
import PrimeFiltration.PrimePowerSchedulerInitial
import PrimeFiltration.PeriodDyadicSchedulerCycles
import PrimeFiltration.TableWeylTidy

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Approx QL.Boot Module NumberField Matrix OneField RankOne

variable {p cap n δ : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} [IsTotallyReal F]
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}

noncomputable abbrev smoothSchedulerKit [Part3.Apps] [Pow2Rule]
    (θ : Basis (Fin (n+1)) ℚ F) (U : HermitianLattice F (Fin δ)) (m N M Θ : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) δ) : Kit δ :=
  tableShapeKit m T one x (WrittenSaturated θ U) WrittenSaturated.rank
    (fun W => writtenDegreeCorners T x.2 (W.map Subtype.val)) (periodPolygonBound (n+1) N δ M Θ)

/-- Execute the cycles with computed initial forms, determinant calls and
square roots. The caller supplies the descent branch of the handler. -/
noncomputable def smoothSchedulerCycles [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (primePowerCalibration cap p (n+1), δ, η))
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ) :
    let P := setting h
    let N := primePowerCalibration cap p (n+1)
    let Θ := thetaOf N δ P.D
    let R := smoothSchedulerKit θ U.lat ((n+1)*p) N P.M Θ T one x
    (∀ q : R.descSig.Query, Alg (WrittenImprovementSig (n+1)) (R.descSig.Answer q)) →
      Alg (WrittenImprovementSig (n+1)) (R.Tab P.D × (List R.Sub × R.Tab P.D)) := by
  intro P N Θ R desc
  let W : List R.Sub := [writtenSaturatedZero θ U.lat, writtenSaturatedWhole θ x U.lat hx]
  let handler (q : (R.descSig ⊞ R.rootSig).Query) :
      Alg (WrittenImprovementSig (n+1)) ((R.descSig ⊞ R.rootSig).Answer q) :=
    match q with
    | .inl q => desc q
    | .inr q => (smoothSchedulerRoot p T one x q.1 q.2).retry.inl
  exact ((smoothDeterminantCalls p P.D T one x).retry.inl).bind fun entries =>
    (Alg.step [] ((smoothDeterminantTable T one x entries : R.Tab P.D),
      (tableInitialTable T one x : R.Tab P.D), W, periodInitialSlack T x)).bind fun (O,C,W,a) =>
    ((cycles (R := R) (D := P.D) P.M η O C W a).subst handler).bind fun r => pure (O,r)

noncomputable def smoothSchedulerComparisonModel [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℝ} {Θ : ℚ} (P : Setting Const.boot N δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (row : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (((n+1)*p : ℕ) : ℝ))
    (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :=
  let X := tableComputedShapeModel P calibration (m₁ := (n+1)*p) row B hB hT one hOne U x hx v₀
  { X with Root := fun {ν} c => X.Root c ∧ PeriodRootComparison θ U (ν := ν) c }

set_option maxHeartbeats 5200000 in
theorem smoothSchedulerCycles_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℚ} (h : ParOk (primePowerCalibration cap p (n+1), δ, η))
    (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ (v : Place F) j, |v (θ j)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (answers : AllowedAnswers (WrittenImprovementSig (n+1))) :
    let P := setting h
    let callΘ := primePowerCallTheta cap p (n+1) δ η
    let N := primePowerCalibration cap p (n+1)
    let Θ := thetaOf N δ P.D
    let R := smoothSchedulerKit θ U.lat ((n+1)*p) N P.M Θ T one x
    let row (v : Place F) : ∑ j, |v (θ j)| ≤ (((n+1)*p : ℕ) : ℝ) :=
      (Finset.sum_le_sum (fun j _ => short v j)).trans_eq (by simp [Nat.cast_mul])
    let X := smoothSchedulerComparisonModel (p := p) P rfl row B hB hT one hOne U x hx v₀
    let trim := TableSchedulerTrim ((n+1)*p) T one x
    let ok := WrittenImprovementCalls (n := n+1) ((n+1)*p) callΘ (periodSchedulerSamplingRank (n+1) δ P.D)
    ∀ (desc : ∀ q : R.descSig.Query, Alg (WrittenImprovementSig (n+1)) (R.descSig.Answer q)),
    (∀ q, X.DescOk q → (desc q).Abides answers ok (X.descTidy trim q)) →
    (smoothSchedulerCycles h U x hx T one desc).Abides answers ok
      (fun r => X.Inv r.1 r.2.2 r.2.1 (η / (4*tau δ)) ∧ X.Roots r.2.2) := by
  intro P callΘ N Θ R row X trim ok desc descent
  let W : List R.Sub := [writtenSaturatedZero θ U.lat, writtenSaturatedWhole θ x U.lat hx]
  let C : R.Tab P.D := tableInitialTable T one x
  let a := periodInitialSlack T x
  let handler (q : (R.descSig ⊞ R.rootSig).Query) :
      Alg (WrittenImprovementSig (n+1)) ((R.descSig ⊞ R.rootSig).Answer q) :=
    match q with
    | .inl q => desc q
    | .inr q => (smoothSchedulerRoot p T one x q.1 q.2).retry.inl
  let bound := periodSchedulerSamplingRank (n+1) δ P.D
  have det := (smoothDeterminantCalls_spec P rfl hz B hB short degree hT one hOne U x hx v₀
    (fun q => answers (.inl q))).1
  have dcap : n+1 ≤ bound := Nat.le_mul_of_pos_right _ (by positivity)
  have pre : ((smoothDeterminantCalls p P.D T one x).retry.inl).Abides answers ok
      (fun entries => X.Ones (smoothDeterminantTable T one x entries)) := by
    apply Alg.Abides.inl
    exact ⟨Alg.Sure.retry fun y ho => det.sure _ ho y rfl,
      det.asks.retry.mono fun q => OnInstance.mono dcap q⟩
  unfold smoothSchedulerCycles
  refine pre.bind fun entries ones => ?_
  apply Alg.Abides.step_bind
  let O : R.Tab P.D := smoothDeterminantTable T one x entries
  obtain ⟨init,first⟩ := tableInitialTable_inv P rfl row B hB hT one hOne U x hx v₀
    (primePowerInitialSlack_near hT B hB U x hx) O ones
  have inv : X.Inv O C W a :=
    ⟨⟨init.ones,init.family,init.bot,init.top,init.le,init.slack⟩,init.term,init.increasing⟩
  have execution : (cycles (R := R) (D := P.D) P.M η O C W a).Abides (X.tidy trim)
      (Sum.elim (X.DescIn a) X.RootOk)
      (fun r => X.Inv O r.2 r.1 (η / (4*tau δ)) ∧ X.Roots r.2) :=
    ⟨fun r out => inv.cycles_sure Const.boot_good first r (out.mono (X.tidy_le trim)),
      fun q asked => inv.cycles_asks Const.boot_good q (asked.mono (X.tidy_le trim))⟩
  have actual := execution.subst (h := handler) fun q hq => by
    cases q with
    | inl q => exact descent q hq.ok
    | inr q =>
      have ask := smoothSchedulerRoot_spec P rfl hz B hB short degree hT one hOne U x hx v₀ q.1 q.2
        (fun a => periodSchedulerSamplingRank_le (D := P.D) ((cols_shape_le a).trans (by
          have cols := hq.2.1
          change 2 * q.1.cols ≤ P.D at cols
          omega))) (fun q => answers (.inl q)) hq
      refine ⟨?_, Alg.Asks.inl ask.1.asks.retry⟩
      intro r out
      have chosen := Alg.out_retry.1 (Alg.out_inl.1 out)
      have semantic := ask.1.sure _ chosen r rfl
      refine ⟨fun input => ?_, ?_⟩
      · obtain ⟨maj, root, scale⟩ := semantic.1 input
        exact ⟨maj, ⟨root, semantic.2⟩, scale⟩
      · exact smoothSquare_tidy p ((n+1)*p) T one x q.2 (fun v => answers (.inl v)) r chosen
  exact actual.bind fun r result => .pure result

end PrimeFiltration
