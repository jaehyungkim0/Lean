import SubexponentialFiltration.SeedProbability
import SubexponentialFiltration.PlaneRecursionLaw
import SubexponentialFiltration.WeakPlaneProbability

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

/-- Bounded retries for both the classical leaf and every improvement
node preserve explicit failure. The factor sequence is written data. -/
noncomputable def weakPlaneBody [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m J R : ℕ) [NeZero m] (A : ℕ → ℕ) (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (j : ℕ) (q : GeneralPlaneRequest (n+1)) :=
  Alg.tries 2 (weakPlaneStage m J (A j) R (A (j+1) : ℚ) D₀ T one q)

noncomputable def weakPlaneRun [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m k J R : ℕ) [NeZero m] (A : ℕ → ℕ) (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ) :=
  closePlaneCalls (classicalPlaneSeed m k 6 T one (A 0 : ℚ)) (weakPlaneBody m J R A D₀ T one)

theorem weakPlaneRun_sound [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m k J R : ℕ) [NeZero m] (A : ℕ → ℕ) (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (j : ℕ) (q : GeneralPlaneRequest (n+1)) :
    (weakPlaneRun m k J R A D₀ T one j q).Sure ⊤
      (fun out => ∀ H ∈ out, generalFormAccept T q.1 (A j : ℚ) q.2 H) := by
  apply closePlaneCalls_sound _ _ (fun j q H => generalFormAccept T q.1 (A j : ℚ) q.2 H)
      (fun q => classicalPlaneSeed_sound m k 6 T one _ q ⊤) _ j q
  intro j q o trace a mem
  have eq : o = some a := mem
  subst o
  exact weakPlaneStage_sound m J (A j) R (A (j+1)) D₀ T one q ⊤ _ (Alg.out_tries trace) a rfl

private theorem eighth_eq : ENNReal.ofReal (1/8 : ℝ) = (1/8 : ℝ≥0∞) := by simp
private theorem half_eq : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by simp

private theorem seedRetryBound : (6 : ℝ≥0∞)*(1/2)^6 ≤ 1/8 := by
  rw [← half_eq,← eighth_eq,← ENNReal.ofReal_pow (by norm_num)]
  have six : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
  rw [six,← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

private theorem bodyRetryBound (J : ℕ) : ((1/8 : ℝ≥0∞)^binaryAttempts J+1/8)^2 ≤ 1/8 := by
  have q : (1/8 : ℝ≥0∞) ≤ 1 := by norm_num
  have nonzero : 1 ≤ binaryAttempts J := by unfold binaryAttempts; omega
  have cap : (1/8 : ℝ≥0∞)^binaryAttempts J ≤ 1/8 := by
    simpa only [pow_one] using pow_le_pow_right_of_le_one' q nonzero
  refine (pow_le_pow_left' (add_le_add cap (le_refl (1/8 : ℝ≥0∞))) 2).trans ?_
  rw [← eighth_eq,← ENNReal.ofReal_add (by norm_num) (by norm_num),← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem planePolicy_bad {n : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (q : GeneralPlaneRequest n) (A : ℚ)
    (call : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n)))
    (sure : (call q).Sure gauss.ans (fun o => ∀ H ∈ o, generalFormAccept T q.1 A q.2 H))
    (bound : (call q).prob gauss (· = none) ≤ 1/8) :
    ∀ μ ∈ planePossibleLaws gauss call q, μ.prob {o | ¬ ∃ H ∈ o, generalFormAccept T q.1 A q.2 H} ≤ 1/8 := by
  intro μ hm
  have eq : μ.prob {o | ¬ ∃ H ∈ o, generalFormAccept T q.1 A q.2 H} = μ.prob {o | o = none} :=
    PMF.pr_congr_support fun a ha => by
      cases a with
      | none => simp
      | some H =>
        have good := planePossibleLaws_sound hm sure _ ha H rfl
        simp [good]
  rw [eq]
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1/8)).mp
  simpa using (planePossibleLaws_probability hm (· = none)).trans bound

theorem shearPromise {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (w : WrittenShearQuery n) (hw : ValidShear w)
    (noLine : ¬ ∃ Y, (decodeShear θ w hw).IsLine Y)
    (W : (decodeShear θ w hw).data.lat.Saturated) (rank : moduleRank W.1 = 1) :
    (decodeShear θ w hw).data.lat.metric.degree W.1 ≤ Real.log (w.2.2 : ℝ)/2 := by
  let q := decodeShear θ w hw
  apply le_of_not_gt
  intro gt
  apply noLine
  refine ⟨W.span,?_⟩
  constructor
  · exact rank
  · change q.kappa < q.data.lat.metric.degree (q.data.lat.saturatedCut W.span).1
    rwa [W.saturatedCut_span]

set_option maxHeartbeats 3300000 in
theorem weakPlaneRun_probability [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [SphereFacts]
    {n m k J R : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (v₀ : Place F) (hJ : 1 ≤ J) (hR : 1 ≤ R) (dim : R^4 = 2*J)
    (A : ℕ → ℕ) (initial : A 0 = seedApproxFactor (n+1) m k)
    {depth : ℕ} (size : ∀ j < depth, R^4 ≤ A j) (powers : ∀ j < depth, IsPow2 (A j : ℚ))
    (gain : ∀ j < depth, ∀ X : ℚ, 1 ≤ X →
      let P := stageCalibration m (n+1) J (determinantAmplitude (n+1) m)
      let Z := gainRoot P (A j) R
      descentTarget P 18 1 (X*Z)/2+10/9 ≤ (A (j+1) : ℚ)*X)
    {Be Ev : ℕ}
    (baseEvents : ∀ q, (classicalPlaneSeed m k 6 T one (A 0 : ℚ) q).events (.on ⊤) ≤ Be)
    (bodyEvents : ∀ j q, (weakPlaneBody m J R A D₀ T one j q).events (.on ⊤) ≤ Ev)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (hx : IsEncodingOf θ x U.lat)
    {X : ℚ} (hX : 1 ≤ X) (degree : U.lat.deg ≤ 0)
    (promise : ∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X/2) :
    (weakPlaneRun m k J R A D₀ T one depth (x,X)).prob gauss (· = none) ≤ 1/8 := by
  induction depth generalizing U x X with
  | zero =>
    have base := classicalPlaneSeed_probability (tries := 6) (k := k) root B hB hT one hOne x U hx
      v₀ hX degree promise
    exact (by simpa only [weakPlaneRun,closePlaneCalls,initial] using base.trans seedRetryBound)
  | succ j ih =>
    let call := weakPlaneRun m k J R A D₀ T one j
    let L := planePossibleLaws gauss call
    have child {W : LatData F (Fin 2)} {y : WrittenLattice (n+1) 2} {Y : ℚ}
        (hy : IsEncodingOf θ y W.lat) (hY : 1 ≤ Y) (deg : W.lat.deg ≤ 0)
        (prom : ∀ V : W.lat.Saturated, moduleRank V.1 = 1 → W.lat.metric.degree V.1 ≤ Real.log Y/2) :
        (call (y,Y)).prob gauss (· = none) ≤ 1/8 :=
      ih (fun i hi => size i (by omega)) (fun i hi => powers i (by omega))
        (fun i hi => gain i (by omega)) W y hy hY deg prom
    have legal {y : WrittenLattice (n+1) 2} {Y : ℚ} :
        (call (y,Y)).Sure gauss.ans (fun o => ∀ f ∈ o, generalFormAccept T y (A j : ℚ) Y f) :=
      fun o out => weakPlaneRun_sound m k J R A D₀ T one j (y,Y) o (out.mono (fun _ _ _ => trivial))
    have seed := planePolicy_bad T (x,X) (A j : ℚ) call legal (child hx hX degree promise)
    have shear (w : WrittenShearQuery (n+1)) (hw : ValidShear w)
        (noLine : ¬ ∃ Y, (decodeShear θ w hw).IsLine Y) :
        ∀ μ ∈ L (tableWrittenFreePlane T one w,w.2.2),
          μ.prob {a | ¬ ∃ H ∈ a, (decodeShear θ w hw).IsForm (A j : ℚ) (H.map θ.equivFun.symm)} ≤ 1/8 := by
      let q := decodeShear θ w hw
      let y := tableWrittenFreePlane T one w
      have enc := decodeShear_freePlane hT B hB one hOne w hw
      have deg : q.data.lat.deg ≤ 0 := (deg_plane q.r_pos q.t).le
      have good := planePolicy_bad T (y,w.2.2) (A j : ℚ) call legal
        (child (W := q.data) enc hw.2.2 deg (shearPromise θ w hw noLine))
      intro μ hm
      refine (PMF.pr_mono _ ?_).trans (good μ hm)
      rintro o bad ⟨f,hf,pass⟩
      obtain ⟨int,lo,hi⟩ := (generalFormAccept_iff hT B hB y q.data enc v₀ _ _ _
        (writtenParentRows_span y enc)).mp pass
      exact bad ⟨f,hf,⟨int,lo,hi⟩⟩
    have step := weakPlaneStage_probability root B hB D₀ cols short hT one hOne U x hx v₀
      hJ hR dim (size j (by omega)) (powers j (by omega)) degree hX (writtenParentRows_span x hx)
      promise L seed shear (gain j (by omega) X hX)
    exact (closePlaneCalls_possibleLaws _ _ baseEvents bodyEvents j (x,X)).trans
      ((Alg.prob_tries (N := 2) step).trans (bodyRetryBound J))

end SubexponentialFiltration
