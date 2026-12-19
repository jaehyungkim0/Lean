import PrimeFiltration.PeriodSchedulerImprovement

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Module NumberField
open scoped ENNReal

/-- Attach the proof of saturation to a successful coordinate reply.
The encoded answer retains the coordinate group exactly. -/
noncomputable def periodSchedulerImprovementReply {n δ r : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) (U : HermitianLattice F (Fin δ)) (a : WrittenImprovementOutput n r δ) :
    Option (WrittenNormalizedMajorant n r ⊕ WrittenSaturated θ U) := by
  classical
  cases a with
  | inl c => exact some (.inl c)
  | inr Y =>
    exact if h : ∃ W : U.Saturated, Y.map (periodReadTableau θ (Equiv.refl _)) = W.1.restrictScalars ℤ then
      some (.inr ⟨Y,h⟩) else none

theorem periodSchedulerImprovementReply_certified {n δ r : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) (U : HermitianLattice F (Fin δ)) (Y : WrittenSaturated θ U) :
    periodSchedulerImprovementReply θ U (.inr (α := WrittenNormalizedMajorant n r) Y.1) = some (.inr Y) := by
  classical
  rcases Y with ⟨Y,h⟩
  simp [periodSchedulerImprovementReply, h]

variable {p n δ D Θ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 2400000 in
theorem periodSchedulerImprovement_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℝ} (P : Setting Const.boot N δ η) (calibration : P.cQ = 22 * Real.log (Θ : ℚ))
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (init : WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω δ g)))
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1)))
    (target : ℚ) (budget : PeriodSchedulerImprovementBudget p n δ g j (writtenShapeRank ((2*j) • ω δ g)) Θ)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ Θ) (dyadic : IsPow2 (Θ : ℚ))
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ dyadic planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32)
    (topDim : writtenShapeRank ((2*j) • ω δ g)*n ≤ D)
    (subDim : ∀ a : Pset δ g j, writtenShapeRank (nuOf g (2*j) a.1)*n ≤ D)
    (answers : AllowedAnswers (WrittenImprovementSig n)) :
    let X := periodComputedShapeModel P calibration hz pres size realField U x hx v₀
    X.DescOk ⟨(g,j),init,children,target⟩ →
    let raw := periodSchedulerImprovementRaw hg p Θ (writeCells A) x planeScale target init children
    let run := raw.bind fun a => Alg.step [] (a.bind (periodSchedulerImprovementReply θ U.lat))
    run.Abides answers (WrittenImprovementCalls p Θ D)
      (fun out => ∀ a ∈ out, X.descAns ⟨(g,j),init,children,target⟩ a) ∧
    run.prob (gauss.add laws) (· = none) ≤ 1/8 := by
  intro X hIn raw run
  let t := fun a : Option (WrittenImprovementOutput n (writtenShapeRank ((2*j) • ω δ g)) δ) =>
    a.bind (periodSchedulerImprovementReply θ U.lat)
  have rawSpec ans := periodSchedulerImprovementRaw_spec P calibration hz pres size realField U x hx v₀
    hg init children target budget lo hi dyadic laws failure plane accurate topDim subDim ans hIn
  have helper (ans) (a) (out : raw.Out ans (some a)) :
      ∃ b, periodSchedulerImprovementReply θ U.lat a = some b ∧
        X.descAns ⟨(g,j),init,children,target⟩ b := by
    have good := (rawSpec ans).1.sure _ out a rfl
    cases a with
    | inl c => exact ⟨.inl c, rfl, good⟩
    | inr Y =>
      obtain ⟨cert, result⟩ := good
      exact ⟨.inr ⟨Y,cert⟩, periodSchedulerImprovementReply_certified θ U.lat ⟨Y,cert⟩,result⟩
  refine ⟨⟨?_,(rawSpec answers).1.asks.bind fun _ _ => .step⟩,?_⟩
  · intro o out a ha
    obtain ⟨v,hv,step⟩ := Alg.out_bind.1 out
    have eq : o = t v := Alg.out_step.1 step
    cases v with
    | none => simp [eq,t] at ha
    | some b =>
      obtain ⟨d,hd,h⟩ := helper answers b hv
      have same : o = some d := eq.trans hd
      have equal : a = d := Option.some.inj (ha.symm.trans same)
      exact equal.symm ▸ h
  · change (raw.bind fun a => Alg.step [] (t a)).prob (gauss.add laws) (· = none) ≤ 1/8
    rw [Alg.prob_bind_step]
    refine (Alg.prob_mono (t := raw) (Q := (· = none)) ?_).trans (rawSpec answers).2
    intro a out h
    cases a with
    | none => rfl
    | some b =>
      obtain ⟨d,hd,_⟩ := helper (gauss.add laws).ans b out
      have bad : some d = none := hd.symm.trans h
      cases bad

end PrimeFiltration.OneField
