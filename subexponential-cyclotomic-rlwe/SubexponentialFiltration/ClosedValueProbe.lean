import SubexponentialFiltration.ValueProbe
import SubexponentialFiltration.WeakPlaneRecursion
import SubexponentialFiltration.PlaneMaximum

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo QL.Shape PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

noncomputable def closedValueProbe [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m J A j₀ : ℕ) [NeZero m] (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) (X : ℚ)
    (call : GeneralPlaneRequest (n+1) → Alg SamplingAndCoins (Option (WrittenPlaneForm (n+1)))) :
    Alg SamplingAndCoins (Option (StoredRow (n+1) (2*J))) :=
  closePlaneBody call (valueProbeBody m J A j₀ D₀ T one x X)

set_option maxHeartbeats 3500000 in
theorem closedValueProbe_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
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
    (call : GeneralPlaneRequest (n+1) → Alg SamplingAndCoins (Option (WrittenPlaneForm (n+1))))
    (callSure : ∀ q, (call q).Sure gauss.ans (fun o => ∀ H ∈ o, generalFormAccept T q.1 (A : ℚ) q.2 H))
    (callProb : ∀ (W : LatData F (Fin 2)) (y : WrittenLattice (n+1) 2) (_hy : IsEncodingOf θ y W.lat)
      (Y : ℚ), 1 ≤ Y → W.lat.deg ≤ 0 →
      (∀ V : W.lat.Saturated, moduleRank V.1 = 1 → W.lat.metric.degree V.1 ≤ Real.log (Y : ℝ)/2) →
      (call (y,Y)).prob gauss (· = none) ≤ 1/8)
    {E : ℕ} (events : ∀ q, (call q).events (.on ⊤) ≤ E) :
    let P := stageCalibration m (n+1) J (determinantAmplitude (n+1) m)
    let r := valueRatio P A (n+1) j₀
    (∀ j, 2 ≤ j → j ≤ J → ((2*j : ℕ) : ℝ) ≤ binarySchedule A r (j-1)) →
    (800*(P : ℝ)^5*(A : ℝ)^2 ≤ √(2*(j₀ : ℝ))) →
    ((j₀ : ℝ)*Real.log (1600*(P : ℝ)^5*(A : ℝ)^2) ≤ (J : ℝ)/(50*((n+1 : ℕ) : ℝ))) →
    ∀ X : ℚ, 1 ≤ X →
      let run := closedValueProbe m J A j₀ D₀ T one x X call
      let u := planeMaximum U.lat
      run.Sure ⊤ (fun o => ∀ _ ∈ o, u ≤ Real.log X/2+1/(128*((n+1 : ℕ) : ℝ))) ∧
      (u ≤ Real.log X/2 → run.prob gauss (· = none) ≤ 1/4) := by
  intro P r grow fast head X hX run u
  let L := planePossibleLaws gauss call
  have shear (w : WrittenShearQuery (n+1)) (hw : ValidShear w)
      (noLine : ¬ ∃ Y, (decodeShear θ w hw).IsLine Y) :
      ∀ μ ∈ L (tableWrittenFreePlane T one w,w.2.2),
        μ.prob {a | ¬ ∃ H ∈ a, (decodeShear θ w hw).IsForm (A : ℚ) (H.map θ.equivFun.symm)} ≤ 1/8 := by
    let q := decodeShear θ w hw
    let y := tableWrittenFreePlane T one w
    have enc := decodeShear_freePlane hT B hB one hOne w hw
    have deg : q.data.lat.deg ≤ 0 := (deg_plane q.r_pos q.t).le
    have good := planePolicy_bad T (y,w.2.2) (A : ℚ) call (callSure _)
      (callProb q.data y enc w.2.2 hw.2.2 deg (shearPromise θ w hw noLine))
    intro μ hm
    refine (PMF.pr_mono _ ?_).trans (good μ hm)
    rintro o bad ⟨f,hf,pass⟩
    obtain ⟨int,lo,hi⟩ := (generalFormAccept_iff hT B hB y q.data enc v₀ _ _ _
      (writtenParentRows_span y enc)).mp pass
    exact bad ⟨f,hf,⟨int,lo,hi⟩⟩
  have spec := valueProbeBody_spec root B hB D₀ cols short hT one hOne U x hx v₀ hJ hj₀ hcut hA
    Apow degree hX (writtenParentRows_span x hx) L shear grow fast head
  obtain ⟨u0,linele,upper⟩ := planeMaximum_spec U.lat degree
  have xl0 : 0 ≤ Real.log (X : ℝ)/2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hX)) (by norm_num)
  constructor
  · intro out outRun a ha
    exact upper _ (add_nonneg xl0 (by positivity)) ((closePlaneBody_sound call spec.1) _ outRun a ha)
  · intro hxlog
    have prom (W : U.lat.Saturated) (rk : moduleRank W.1 = 1) :
        U.lat.metric.degree W.1 ≤ Real.log X/2 := (linele W rk).trans hxlog
    have seed := planePolicy_bad T (x,X) (A : ℚ) call (callSure _) (callProb U x hx X hX degree prom)
    have p := (closePlaneBody_probability call _ events (· = none)).trans (spec.2 prom seed)
    refine p.trans ?_
    have eighth : ENNReal.ofReal (1/8 : ℝ) = (1/8 : ℝ≥0∞) := by simp
    have fourth : ENNReal.ofReal (1/4 : ℝ) = (1/4 : ℝ≥0∞) := by simp
    rw [← eighth,← fourth,← ENNReal.ofReal_pow (by norm_num),← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end SubexponentialFiltration
