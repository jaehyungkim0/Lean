import SubexponentialFiltration.ValueAscent
import SubexponentialFiltration.WeakPlaneProbability

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

noncomputable def valueProbeBody [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m J A j₀ : ℕ) [NeZero m] (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) (X : ℚ) :
    Alg (PlaneBodySig (n+1)) (Option (StoredRow (n+1) (2*J))) :=
  let trial := (Alg.ask (S := PlaneBodySig (n+1)) (.inr (x,X))).bind (guardGeneralForm T x A X)
  (Alg.tries 2 trial).andThen fun H =>
    let seed := writtenPlaneSeed x H (2*A*X)
    (readValueTensor J (valueAscent m J A j₀ D₀ T one x X seed)).subst (liftShearCall T one)

set_option maxHeartbeats 3900000 in
theorem valueProbeBody_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {n m J A j₀ : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hJ : 1 ≤ J) (hj₀ : 1 ≤ j₀) (hcut : j₀ ≤ J) (hA : 1 ≤ A)
    (Apow : IsPow2 (A : ℚ)) (degree : U.lat.deg ≤ 0)
    {X : ℚ} (hX : 1 ≤ X)
    (basisSpan : Submodule.span ℤ (Set.range fun i u => θ.equivFun.symm (periodParentRows x i u)) =
      U.lat.carrierModule.restrictScalars ℤ)
    (L : Laws (generalPlaneSig (n+1)))
    (shearLaw : ∀ w : WrittenShearQuery (n+1), ∀ hw : ValidShear w,
      let plane := decodeShear θ w hw
      (¬ ∃ Y, plane.IsLine Y) → ∀ μ ∈ L (tableWrittenFreePlane T one w,w.2.2),
        μ.prob {a | ¬ ∃ H ∈ a, plane.IsForm (A : ℚ) (H.map θ.equivFun.symm)} ≤ 1/8) :
    let b := determinantAmplitude (n+1) m
    let P := stageCalibration m (n+1) J b
    let r := valueRatio P A (n+1) j₀
    (∀ j, 2 ≤ j → j ≤ J → ((2*j : ℕ) : ℝ) ≤ binarySchedule A r (j-1)) →
    (800*(P : ℝ)^5*(A : ℝ)^2 ≤ √(2*(j₀ : ℝ))) →
    ((j₀ : ℝ)*Real.log (1600*(P : ℝ)^5*(A : ℝ)^2) ≤ (J : ℝ)/(50*((n+1 : ℕ) : ℝ))) →
    let run := valueProbeBody m J A j₀ D₀ T one x X
    run.Sure ⊤ (fun out => ∀ _ ∈ out, ∀ W : U.lat.Saturated, moduleRank W.1 = 1 →
      U.lat.metric.degree W.1 ≤ Real.log (X : ℝ)/2+1/(128*((n+1 : ℕ) : ℝ))) ∧
    ((∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X/2) →
      (∀ μ ∈ L (x,X), μ.prob {a | ¬ ∃ H ∈ a, generalFormAccept T x (A : ℚ) X H} ≤ 1/8) →
      run.prob (gauss.add L) (· = none) ≤ (1/8 : ℝ≥0∞)^2+1/8) := by
  classical
  intro b P r grow large head run
  let LS := shearCallLaws T one L
  let lab := gauss.add LS
  let overall := gauss.add L
  let seedTrial := (Alg.ask (S := PlaneBodySig (n+1)) (.inr (x,X))).bind (guardGeneralForm T x (A : ℚ) X)
  have seedFailure (seedLaw : (∀ μ ∈ L (x,X), μ.prob {a | ¬ ∃ H ∈ a, generalFormAccept T x (A : ℚ) X H} ≤ 1/8)) : seedTrial.prob overall (· = none) ≤ 1/8 := by
    let q : (PlaneBodySig (n+1)).Query := .inr (x,X)
    let filt (a : Option (WrittenPlaneForm (n+1))) :=
      a.filter (fun h => decide (generalFormAccept T x (A : ℚ) X h))
    change (Alg.ask q).prob overall (fun a => filt a = none) ≤ _
    let bad (a : Option (WrittenPlaneForm (n+1))) := ¬ ∃ H ∈ a, generalFormAccept T x (A : ℚ) X H
    have bound := Alg.prob_ask_le (L := overall) (q := q) (P := bad) (r := (1/8 : ℝ)) seedLaw
    refine (Alg.prob_mono (ans := overall.ans) ?_).trans (bound.trans_eq (by simp))
    rintro (_ | H) _ fail
    · simp [bad]
    · change ¬ ∃ H' ∈ (some H : Option (WrittenPlaneForm (n+1))), generalFormAccept T x (A : ℚ) X H'
      rintro ⟨h,eq,good⟩
      have hh : H = h := by simpa using eq
      subst h
      simp [filt,good] at fail
  have sc : (0 : ℚ) < 2*A*X := by
    have ap : 0 < A := hA
    have xp := zero_lt_one.trans_le hX
    positivity
  have Ppos : 0 < P := by dsimp [P,stageCalibration]; positivity
  have precision := valueSchedule_precision (Nat.succ_pos n) Ppos (Nat.succ_le_iff.mp hA) hj₀ hcut head
  have subproof (ans : AllowedAnswers (PlaneBodySig (n+1))) (H : WrittenPlaneForm (n+1))
      (trace : (Alg.tries 2 seedTrial).Out ans (some H)) :=
    show let seed := writtenPlaneSeed x H (2*A*X)
      let raw := valueAscent m J A j₀ D₀ T one x X seed
      (readValueTensor J raw).Sure ⊤ (fun out => ∀ _ ∈ out, ∀ W : U.lat.Saturated, moduleRank W.1 = 1 →
        U.lat.metric.degree W.1 ≤ Real.log (X : ℝ)/2+1/(128*((n+1 : ℕ) : ℝ))) ∧
      ((∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X/2) →
        (readValueTensor J raw).prob lab (· = none) ≤ 1/8) from by
      intro seed raw
      obtain ⟨a,_,accepted⟩ := Alg.out_bind.mp (Alg.out_tries trace)
      have test := ((guardGeneralForm_sound T x (A : ℚ) X a ans) _ accepted H rfl).2
      obtain ⟨int,_,upper⟩ := (generalFormAccept_iff hT B hB x U hx v₀ H A X basisSpan).mp test
      have hi : TotLe (H.map θ.equivFun.symm) (((2*A*X/2 : ℚ) : F) • U.T) := by
        simpa only [show (2*(A : ℚ)*X/2) = A*X by ring] using upper
      obtain ⟨good,scale⟩ := writtenPlaneSeed_spec θ U x hx v₀ H (2*A*X) sc int hi
      have spec := valueAscent_spec root B hB D₀ cols short hT one hOne U x hx v₀ hJ hA Apow
        degree hX seed good scale.le LS grow large
        (fun j hj hi t hw noLine => liftShearCall_failure θ T one L A _ hw (shearLaw _ hw noLine)) ⊤
      obtain ⟨sound,prob⟩ := readValueTensor_certifies θ U hX (Nat.succ_le_iff.mp hJ) raw ⊤ lab
        spec.1 precision
      exact ⟨sound,fun promise => prob.trans_le (spec.2 promise)⟩
  constructor
  · intro out trace a mem
    have eq : out = some a := mem
    subst out
    obtain ⟨H,ht,ho⟩ := Alg.out_andThen.mp trace
    have cert := (subproof ⊤ H ht).1
    exact (Alg.Sure.subst (fun _ _ _ => trivial) cert) _ ho a rfl
  · intro prom seedLaw
    change ((Alg.tries 2 seedTrial).andThen _).prob overall (· = none) ≤ _
    refine Alg.prob_andThen (Alg.prob_tries (seedFailure seedLaw)) (fun H trace => ?_)
    exact (Alg.prob_subst_le (fun q _ f => (liftShearCall_among T one L q).le_fn f)).trans
      ((subproof overall.ans H trace).2 prom)

end SubexponentialFiltration
