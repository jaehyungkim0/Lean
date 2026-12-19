import SubexponentialFiltration.BinaryImprove
import SubexponentialFiltration.CalibratedAscentAsks
import SubexponentialFiltration.CalibratedDescentCost
import SubexponentialFiltration.DeterminantTableAsks

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

set_option maxHeartbeats 3600000 in
theorem binaryImprove_asks [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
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
    (ans : AllowedAnswers (WrittenImprovementSig (n+1))) :
    (binaryImprove m J A R c attempts D₀ T one x X seed).Asks ans
      (Sum.elim (OnInstance ((4*J+1)*(n+1))) (fun _ => True)) := by
  let b := determinantAmplitude (n+1) m
  let P := stageCalibration m (n+1) J b
  let r := boundedGainRatio P A J
  let Z := gainRoot P A R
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
  let ok := Sum.elim (OnInstance ((4*J+1)*(n+1))) (fun _ : (writtenPlaneSig (n+1)).Query => True)
  have detAsks : initDet.inl.Asks ans ok :=
    (binaryDetTable_asks root B hB hT one hOne U x hx v₀ (fun q => ans (.inl q))).mono
      (fun q fine => fine.mono (Nat.le_mul_of_pos_left _ (by omega)))
      |>.inl
  unfold binaryImprove
  refine Alg.Asks.andThen detAsks fun w got => ?_
  have valid := Alg.out_inl.mp got
  have first := calibratedAscendingTable_asks (attempts := attempts) root B hB D₀ cols short hT one hOne
    U x hx v₀ hJ hA' Apow hb hX r rates (fun _ hj _ => boundedGainSchedule_grow hP hA hj)
    (fun _ hj hi => boundedGainSchedule_advance (Nat.succ_le_iff.mp hA') hP hj hi)
    seed seedGood seedCap (binaryDetRead w)
    (fun k hk => (data _ w valid k hk).1) (fun k hk => (data _ w valid k hk).2) ans
  refine Alg.Asks.andThen first fun rows received => ?_
  have asc := calibratedAscendingTable (attempts := attempts) root B hB D₀ cols short hT one hOne U x hx v₀
    hJ hA' Apow hb hX r rates (fun _ hj _ => boundedGainSchedule_grow hP hA hj)
    (fun _ hj hi => boundedGainSchedule_advance (Nat.succ_le_iff.mp hA') hP hj hi)
    seed seedGood seedCap (binaryDetRead w) (fun k hk => (data _ w valid k hk).1)
    (fun k hk => (data _ w valid k hk).2) (.on ⊤) (ε := 1) (fun _ _ _ _ _ _ _ _ => PMF.pr_le_one ..) ans
  have old := asc.1 _ received rows rfl
  have last := completeBinaryDescent_asks (c := c) (attempts := attempts) root B hB shortSum hT one hOne x U hx v₀
    hJ zx rows (binaryDetRead w) old
    (fun _ hl _ hk ho => gainDescent_oldCap (Nat.succ_le_iff.mp hA') hP (Nat.succ_le_iff.mp hJ)
        hk hl hX zOne zHigh zLow ho)
    (fun k hk => (data _ w valid k (by omega)).1) (fun q => ans (.inl q))
  exact (last.mono (OnInstance.mono (Nat.mul_le_mul_right _ (by omega)))).inl

end SubexponentialFiltration
