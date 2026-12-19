import SubexponentialFiltration.ValueAscent
import SubexponentialFiltration.CalibratedAscentAsks
import SubexponentialFiltration.DeterminantTableAsks

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField

set_option maxHeartbeats 3100000 in
theorem valueAscent_asks [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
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
    (v₀ : Place F) (hJ : 1 ≤ J) (hA : 1 ≤ A)
    (Apow : IsPow2 (A : ℚ)) (degree : U.lat.deg ≤ 0)
    {X : ℚ} (hX : 1 ≤ X) (seed : StoredRow (n+1) 1)
    (seedGood : (U.weylN (1 • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,seed⟩).2)
    (seedCap : seed.2.2 ≤ 2*A*X)
    (grow : ∀ j, 2 ≤ j → j ≤ J → ((2*j : ℕ) : ℝ) ≤
      binarySchedule A (valueRatio (stageCalibration m (n+1) J (determinantAmplitude (n+1) m)) A (n+1) j₀) (j-1))
    (large : 800*(stageCalibration m (n+1) J (determinantAmplitude (n+1) m) : ℝ)^5*(A : ℝ)^2 ≤ √(2*(j₀ : ℝ)))
    (ans : AllowedAnswers (WrittenImprovementSig (n+1))) :
    (valueAscent m J A j₀ D₀ T one x X seed).Asks ans
      (Sum.elim (OnInstance ((4*J+1)*(n+1))) (fun _ => True)) := by
  let b := determinantAmplitude (n+1) m
  let P := stageCalibration m (n+1) J b
  let r := valueRatio P A (n+1) j₀
  have hn : 0 < n+1 := Nat.succ_pos _
  have hm : 0 < m := NeZero.pos _
  have hb : 0 < b := by dsimp [b,determinantAmplitude]; positivity
  have hP : 1 ≤ P :=
    (by decide : 1 ≤ 2).trans (stageCalibration_bounds (b := b) hm hn hJ le_rfl).1
  have rates (j : ℕ) (_ : 2 ≤ j) : 1+1/(200*((n+1 : ℕ) : ℝ)) ≤ (r j : ℝ) := by
    have v : (1 : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast hn
    have q : 1/(200*((n+1 : ℕ) : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    unfold r valueRatio
    split
    · push_cast
      have pp : (1 : ℝ) ≤ (P : ℝ)^5 := one_le_pow₀ (by exact_mod_cast hP)
      have aa : (1 : ℝ) ≤ (A : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hA)
      have : (1 : ℝ) ≤ (P : ℝ)^5*(A : ℝ)^2 := one_le_mul_of_one_le_of_one_le pp aa
      rw [Nat.cast_add,Nat.cast_one] at q
      nlinarith only [q,this]
    · push_cast
      exact le_rfl
  have advance (j : ℕ) (hj : 2 ≤ j) (_ : j ≤ J) :
      800*(P : ℝ)^5*(A : ℝ)^2*(binarySchedule A r (j-1) : ℝ)/√(2*(j : ℝ)) ≤
        binarySchedule A r j := by
    have pos := binarySchedule_pos (Nat.succ_le_iff.mp hA) (r := r) (fun k hk =>
      Rat.cast_pos.mp ((by positivity : 0 < 1+1/(200*((n+1 : ℕ) : ℝ))).trans_le (rates k hk))) (j-1)
    have step := valueRatio_step (n := n+1) (j := j) (by omega) large
    obtain ⟨t,rfl⟩ : ∃ t, j = t+2 := ⟨j-2,by omega⟩
    change _ ≤ ((r (t+2)*binarySchedule A r (t+1) : ℚ) : ℝ)
    rw [Rat.cast_mul,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right step (Rat.cast_nonneg.mpr pos.le)
  let initDet := binaryDetTable m (2*J) (binaryAttempts J) T one x
  have det_spec (a : AllowedAnswers SamplingAndCoins) :=
    binaryDetTable_spec (J := 2*J) (attempts := binaryAttempts J) root B hB hT one hOne U x hx v₀ a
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
    ((binaryDetTable_asks root B hB hT one hOne U x hx v₀ (fun q => ans (.inl q))).mono
      (OnInstance.mono (Nat.le_mul_of_pos_left _ (by omega)))).inl
  unfold valueAscent
  refine Alg.Asks.andThen detAsks fun w got => ?_
  have valid := Alg.out_inl.mp got
  exact calibratedAscendingTable_asks (attempts := binaryAttempts J) root B hB D₀ cols short hT one hOne
    U x hx v₀ hJ hA Apow hb hX r rates grow advance seed seedGood seedCap (binaryDetRead w)
    (fun k hk => (data _ w valid k hk).1) (fun k hk => (data _ w valid k hk).2) ans

end SubexponentialFiltration
