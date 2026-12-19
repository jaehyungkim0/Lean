import SubexponentialFiltration.WeakPlaneStage
import SubexponentialFiltration.DescentCalibration
import SubexponentialFiltration.ShearCallLaws

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

set_option maxHeartbeats 3900000 in
theorem weakPlaneStage_probability [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {n m J A R : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hJ : 1 ≤ J) (hR : 1 ≤ R) (dim : R^4 = 2*J) (large : R^4 ≤ A)
    (Apow : IsPow2 (A : ℚ)) (degree : U.lat.deg ≤ 0)
    {X nextA : ℚ} (hX : 1 ≤ X)
    (basisSpan : Submodule.span ℤ (Set.range fun i u => θ.equivFun.symm (periodParentRows x i u)) =
      U.lat.carrierModule.restrictScalars ℤ)
    (promise : ∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X/2)
    (L : Laws (generalPlaneSig (n+1)))
    (seedLaw : ∀ μ ∈ L (x,X), μ.prob {a | ¬ ∃ H ∈ a, generalFormAccept T x (A : ℚ) X H} ≤ 1/8)
    (shearLaw : ∀ w : WrittenShearQuery (n+1), ∀ hw : ValidShear w,
      let plane := decodeShear θ w hw
      (¬ ∃ Y, plane.IsLine Y) → ∀ μ ∈ L (tableWrittenFreePlane T one w,w.2.2),
        μ.prob {a | ¬ ∃ H ∈ a, plane.IsForm (A : ℚ) (H.map θ.equivFun.symm)} ≤ 1/8) :
    let b := determinantAmplitude (n+1) m
    let P := stageCalibration m (n+1) J b
    let Z := gainRoot P A R
    descentTarget P 18 1 (X*Z)/2+10/9 ≤ nextA*X →
    (weakPlaneStage m J A R nextA D₀ T one (x,X)).prob (gauss.add L) (· = none) ≤
      (1/8 : ℝ≥0∞)^binaryAttempts J + 1/8 := by
  classical
  intro b P Z gain
  let ε := (1/8 : ℝ)
  let LS := shearCallLaws T one L
  let lab := gauss.add LS
  let overall := gauss.add L
  let seedTrial := (Alg.ask (S := PlaneBodySig (n+1)) (.inr (x,X))).bind (guardGeneralForm T x (A : ℚ) X)
  have seedFailure : seedTrial.prob overall (· = none) ≤ 1/8 := by
    let q : (PlaneBodySig (n+1)).Query := .inr (x,X)
    let filt (a : Option (WrittenPlaneForm (n+1))) := a.filter (fun h => decide (generalFormAccept T x (A : ℚ) X h))
    have eq : seedTrial.prob overall (· = none) =
        (Alg.ask q).prob overall (fun a => filt a = none) := rfl
    rw [eq]
    let bad (a : Option (WrittenPlaneForm (n+1))) := ¬ ∃ H ∈ a, generalFormAccept T x (A : ℚ) X H
    have bound := Alg.prob_ask_le (L := overall) (q := q)
      (P := bad) (r := ε) seedLaw
    refine (Alg.prob_mono (ans := overall.ans) ?_).trans (bound.trans_eq ?_)
    · rintro (_ | H) _ fail
      · simp [bad]
      · change ¬ ∃ H' ∈ (some H : Option (WrittenPlaneForm (n+1))), generalFormAccept T x (A : ℚ) X H'
        intro e
        obtain ⟨h, eq, good⟩ := e
        have hh : H = h := by simpa using eq
        subst h
        simp [filt,good] at fail
    · simp [ε]
  have dimP (v : Place F) : ∑ i, |v (θ i)| ≤ (((n+1)*m : ℕ) : ℝ) := calc
    _ ≤ ∑ _i : Fin (n+1), (m : ℝ) := Finset.sum_le_sum (fun i _ => hB i ▸ short v i)
    _ = _ := by simp
  have Apos : 0 < A := (pow_pos hR (n := 4)).trans_le large
  have amp : 0 < b := by dsimp [b,determinantAmplitude]; positivity
  have sc : (0 : ℚ) < 2*A*X := by
    have := zero_lt_one.trans_le hX
    positivity
  have loss l (_ : 1 ≤ l) (_ : l ≤ J) := binaryDescent_loss (J := J) (NeZero.pos m) (Nat.succ_pos n) amp (l := l)
  have rest (H : WrittenPlaneForm (n+1)) (trace : (Alg.tries (binaryAttempts J) seedTrial).Out overall.ans (some H)) :
      let seed := writtenPlaneSeed x H (2*A*X)
      let raw := binaryImprove m J A R 18 (binaryAttempts J) D₀ T one x X seed
      ((raw.subst (liftShearCall T one)).bind (guardGeneralForm T x nextA X)).prob
        overall (· = none) ≤ 1/8 := by
    intro seed raw
    obtain ⟨ans, _, accepted⟩ := Alg.out_bind.mp (Alg.out_tries trace)
    have test := ((guardGeneralForm_sound T x (A : ℚ) X ans overall.ans) _ accepted H rfl).2
    obtain ⟨int,_,upper⟩ := (generalFormAccept_iff hT B hB x U hx v₀ H A X basisSpan).mp test
    have hi : TotLe (H.map θ.equivFun.symm) (((2*A*X/2 : ℚ) : F) • U.T) := by
      simpa only [show (2*(A : ℚ)*X/2) = A*X by ring] using upper
    obtain ⟨good,scale⟩ := writtenPlaneSeed_spec θ U x hx v₀ H (2*A*X) sc int hi
    have spec := binaryImprove_spec (c := 18) (attempts := binaryAttempts J)
      root B hB D₀ cols short hT one hOne U x hx v₀ hJ hR dim large Apow degree hX seed good
      scale.le LS (ε := ε) loss
      (fun j hj hJJ t hw noLine =>
        liftShearCall_failure θ T one L A _ hw (shearLaw _ hw noLine)) lab.ans
    let guarded := raw.bind (guardGeneralForm (S := WrittenImprovementSig (n+1)) T x nextA X)
    have valid (H : WrittenPlaneForm (n+1)) (o : raw.Out lab.ans (some H)) :
        generalFormAccept T x nextA X H := by
      obtain ⟨int, lo, hi⟩ := spec.1 _ o H rfl
      exact (generalFormAccept_iff hT B hB x U hx v₀ H nextA X basisSpan).2
        ⟨int,lo,hi.trans (U.pos.smul_mono gain)⟩
    have prob : guarded.prob lab (· = none) ≤ 1/8 := by
      refine ((guardGeneralForm_prob T x nextA X raw lab valid).trans (spec.2 promise)).trans ?_
      exact binaryAttempts_failure (ε := .ofReal ε) (by
        simp [ε])
    have sub : (guarded.subst (liftShearCall T one)).prob overall (· = none) ≤ guarded.prob lab (· = none) :=
      Alg.prob_subst_le (fun q _ f => (liftShearCall_among T one L q).le_fn f)
    have eq : guarded.subst (liftShearCall T one) =
        (raw.subst (liftShearCall T one)).bind (guardGeneralForm T x nextA X) := by
      unfold guarded guardGeneralForm
      simp only [Alg.subst,Alg.subst_step]
    rw [← eq]
    exact sub.trans prob
  change ((Alg.tries (binaryAttempts J) seedTrial).andThen _).prob overall (· = none) ≤ _
  exact Alg.prob_andThen (Alg.prob_tries seedFailure) rest

end SubexponentialFiltration
