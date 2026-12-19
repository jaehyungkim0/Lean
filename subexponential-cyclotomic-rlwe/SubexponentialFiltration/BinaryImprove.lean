import SubexponentialFiltration.CalibratedAscent
import SubexponentialFiltration.CalibratedDescent
import SubexponentialFiltration.DeterminantAmplitude
import SubexponentialFiltration.GainRoot

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

/-- Once the degree-one seed is available, build the determinant table,
sweep the even powers up, and sweep the smaller powers down. The
only plane calls are the metric-independent requests in the ascent. -/
noncomputable def binaryImprove [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m J A R c attempts : ℕ) [NeZero m]
    (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) (X : ℚ) (seed : StoredRow (n+1) 1) :
    Alg (WrittenImprovementSig (n+1)) (Option (WrittenCovariance (n := n+1) (r := 2))) :=
  let P := stageCalibration m (n+1) J (determinantAmplitude (n+1) m)
  let Z := gainRoot P A R
  (binaryDetTable m (2*J) attempts T one x).inl.andThen fun writtenDet =>
    let det := binaryDetRead writtenDet
    (ascendingTable m J A P attempts (stageQuadricCalibration m (n+1)) D₀ T one x X
      (stageChildCutoff m (n+1)) (boundedGainRatio P A J) (binaryInitialRows T one seed) det).andThen fun rows =>
      (completeBinaryDescent m J P c attempts T one x (X*Z) rows det).inl

set_option maxHeartbeats 3600000 in
theorem binaryImprove_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {n m J A R c attempts : ℕ} [NeZero m]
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
    {X : ℚ} (hX : 1 ≤ X) (seed : StoredRow (n+1) 1)
    (seedGood : (U.weylN (1 • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,seed⟩).2)
    (seedCap : seed.2.2 ≤ 2*A*X)
    (laws : Laws (writtenPlaneSig (n+1))) {ε : ℝ} :
    let b := determinantAmplitude (n+1) m
    let P := stageCalibration m (n+1) J b
    let r := boundedGainRatio P A J
    let Z := gainRoot P A R
    (∀ l, 1 ≤ l → l ≤ J → Real.log 4 + Real.log ((b : ℝ)^2)/2 +
      Real.log (periodSquareLoss ((n+1)*m) (n+1) (l • ω 2 1)) ≤
        Real.log (((P : ℝ)*(l+1 : ℕ))^c)) →
    (∀ j, 2 ≤ j → j ≤ J → ∀ t : Fin (n+1) → ℚ,
      let p := binaryAscentParameters (2*j) A P (X^(2*j)*binarySchedule A r (j-1))
      ∀ hw : ValidShear (p.aspect,t,stageChildCutoff m (n+1)),
      let w : WrittenShearQuery (n+1) := (p.aspect,t,stageChildCutoff m (n+1))
      let plane := decodeShear θ w hw
      (¬ ∃ Y, plane.IsLine Y) → ∀ μ ∈ laws w,
        μ.prob {answer | ¬ answer.elim (fun H => plane.IsForm A (H.map θ.equivFun.symm))
          (fun _ => False)} ≤ ε) →
    ∀ ans : AllowedAnswers (WrittenImprovementSig (n+1)),
    let run := binaryImprove m J A R c attempts D₀ T one x X seed
    run.Sure ans (fun out => ∀ a ∈ out, let H := a.map θ.equivFun.symm
      U.lat.IsIntegralForm H ∧ TotLe (((1/3 : ℚ) : F) • U.T) H ∧
        TotLe H (((descentTarget P c 1 (X*Z)/2+10/9 : ℚ) : F) • U.T)) ∧
    ((∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X/2) →
      run.prob (gauss.add laws) (· = none) ≤
        ((2*J+1 : ℕ) : ℝ≥0∞)*(1/2)^attempts +
          ((J-1 : ℕ) : ℝ≥0∞)*(3/4+.ofReal ε)^attempts +
          (J : ℕ)*(1/4)^attempts) := by
  intro b P r Z loss child ans run
  have hn : 0 < n+1 := Nat.succ_pos _
  have hm : 0 < m := NeZero.pos _
  have hb : 0 < b := by dsimp [b,determinantAmplitude]; positivity
  have hP : 1 ≤ P :=
    (by decide : 1 ≤ 2).trans (stageCalibration_bounds (b := b) hm hn hJ le_rfl).1
  have hA : max J 1 ≤ A := max_le (by omega) (by omega)
  have hA' : 1 ≤ A := (le_max_right _ _).trans hA
  have rates (j : ℕ) (hj : 2 ≤ j) : 1+1/(200*((n+1 : ℕ) : ℝ)) ≤ (r j : ℝ) := by
    have v : (1 : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast hn
    have q : 1/(200*((n+1 : ℕ) : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact (by linarith : 1+1/(200*((n+1 : ℕ) : ℝ)) ≤ 2).trans (boundedGainRatio_ge_two hP hA hj)
  obtain ⟨zOne,zHigh,zLow,_⟩ := gainRoot_spec hP hR dim large
  have zx : 1 ≤ X*Z := one_le_mul_of_one_le_of_one_le hX zOne
  let initDet := binaryDetTable m (2*J) attempts T one x
  let ascend writtenDet := ascendingTable m J A P attempts (stageQuadricCalibration m (n+1))
    D₀ T one x X (stageChildCutoff m (n+1)) r (binaryInitialRows T one seed) (binaryDetRead writtenDet)
  let descend writtenDet rows := completeBinaryDescent m J P c attempts T one x (X*Z) rows (binaryDetRead writtenDet)
  have det_spec (a : AllowedAnswers SamplingAndCoins) :=
    binaryDetTable_spec (J := 2*J) (attempts := attempts) root B hB hT one hOne U x hx v₀ a
  have shortSum (v : Place F) : ∑ i, |v (θ i)| ≤ (((n+1)*m : ℕ) : ℝ) := calc
    _ ≤ ∑ _i : Fin (n+1), (m : ℝ) := Finset.sum_le_sum (fun i _ => hB i ▸ short v i)
    _ = _ := by simp
  have data (a : AllowedAnswers SamplingAndCoins) (w : BinaryDets (n+1)) (trace : initDet.Out a (some w))
      (k : ℕ) (hk : k ≤ 2*J) :
      let f := (decodeWeylMajorant θ ⟨k • ω 2 2,binaryDetRead w k⟩).2
      (U.weylN (k • ω 2 2)).IsMajorized f ∧ (f.s : ℝ) ≤ (b : ℝ)^2 := by
    obtain ⟨good, cap⟩ := (det_spec a).1 _ trace w rfl k hk
    have nonpos : (k : ℝ)*U.lat.deg ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) degree
    refine ⟨good,determinantAmplitude_scale hn hm good.s_pos ?_⟩
    change Real.log (((decodeWeylMajorant θ ⟨k • ω 2 2,binaryDetRead w k⟩).2.s : ℚ) : ℝ) ≤ _ at cap
    linarith only [cap,nonpos]
  have up (a : AllowedAnswers (WrittenImprovementSig (n+1))) (w : BinaryDets (n+1))
      (valid : initDet.Out (fun q => a (.inl q)) (some w)) :=
    calibratedAscendingTable (attempts := attempts) root B hB D₀ cols short hT one hOne U x hx v₀ hJ hA' Apow hb
      hX r rates (fun _ hj _ => boundedGainSchedule_grow hP hA hj)
      (fun _ hj hi => boundedGainSchedule_advance (Nat.succ_le_iff.mp hA') hP hj hi)
      seed seedGood seedCap (binaryDetRead w)
      (fun k hk => (data _ w valid k hk).1) (fun k hk => (data _ w valid k hk).2) laws child a
  have down (a : AllowedAnswers (WrittenImprovementSig (n+1))) (w : BinaryDets (n+1))
      (valid : initDet.Out (fun q => a (.inl q)) (some w)) (rows : BinaryRows (n+1))
      (row : (ascend w).Out a (some rows)) := by
    have old := (up a w valid).1 _ row rows rfl
    exact completeBinaryDescent_spec (attempts := attempts) root B hB shortSum hT one hOne x U hx v₀
      hJ hP zx rows (binaryDetRead w) old
      (fun _ hl _ hk ho => gainDescent_oldCap (Nat.succ_le_iff.mp hA') hP (Nat.succ_le_iff.mp hJ)
        hk hl hX zOne zHigh zLow ho)
      (fun k hk => (data _ w valid k (by omega)).1)
      (fun k hk => Real.log_le_log (Rat.cast_pos.mpr (data _ w valid k (by omega)).1.s_pos)
        (data _ w valid k (by omega)).2)
      loss (fun q => a (.inl q))
  constructor
  · intro out trace h mem
    have e : out = some h := mem
    subst out
    have trace' : (initDet.inl.andThen fun w => (ascend w).andThen fun rows => (descend w rows).inl).Out
        ans (some h) := trace
    obtain ⟨w, hdet, tail⟩ := Alg.out_andThen.mp trace'
    obtain ⟨rows, hrows, form⟩ := Alg.out_andThen.mp tail
    exact (down ans w (Alg.out_inl.mp hdet) rows hrows).1 _ (Alg.out_inl.mp form) h rfl
  · intro promise
    change (initDet.inl.andThen fun w => (ascend w).andThen fun rows => (descend w rows).inl).prob
      (gauss.add laws) (· = none) ≤ _
    refine (Alg.prob_andThen ((Alg.prob_inl (L' := laws)).trans_le (det_spec gauss.ans).2)
      (fun w hw => ?_)).trans_eq (add_assoc _ _ _).symm
    have hw' := Alg.out_inl.mp hw
    have asc := (up (gauss.add laws).ans w hw').2 promise
    exact Alg.prob_andThen asc (fun rows trace =>
      (Alg.prob_inl (L' := laws)).trans_le (down (gauss.add laws).ans w hw' rows trace).2)

end SubexponentialFiltration
