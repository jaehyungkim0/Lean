import SubexponentialFiltration.CalibratedAscent
import SubexponentialFiltration.AscendingTableCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent PrimeFiltration OneField Matrix Module NumberField

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem calibratedAscendingTable_asks [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {n m J A b attempts : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice n 2) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (_hJ : 1 ≤ J) (hA : 1 ≤ A) (Apow : IsPow2 (A : ℚ)) (hb : 0 < b)
    {X : ℚ} (hX : 1 ≤ X) (r : ℕ → ℚ)
    (rates : ∀ k ≥ 2, 1+1/(200*(n : ℝ)) ≤ (r k : ℝ))
    (grow : ∀ j, 2 ≤ j → j ≤ J → ((2*j : ℕ) : ℝ) ≤ binarySchedule A r (j-1))
    (advance : ∀ j, 2 ≤ j → j ≤ J →
      800*(stageCalibration m n J b : ℝ)^5*(A : ℝ)^2*(binarySchedule A r (j-1) : ℝ)/√(2*(j : ℝ)) ≤
        binarySchedule A r j)
    (L : StoredRow n 1)
    (Lgood : (U.weylN (1 • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,L⟩).2)
    (Lcap : L.2.2 ≤ 2*A*X)
    (det : BinaryDetMajorants n)
    (detGood : ∀ k ≤ 2*J, (U.weylN (k • ω 2 2)).IsMajorized (decodeWeylMajorant θ ⟨_,det k⟩).2)
    (detCap : ∀ k ≤ 2*J, ((det k).2.2 : ℝ) ≤ (b : ℝ)^2)
    (ans : AllowedAnswers (WrittenImprovementSig n)) :
    (ascendingTable m J A (stageCalibration m n J b) attempts (stageQuadricCalibration m n)
      D₀ T one x X (stageChildCutoff m n) r (binaryInitialRows T one L) det).Asks ans
      (Sum.elim (OnInstance ((4*J+1)*n)) (fun _ => True)) := by
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have hn : 0 < n := dim ▸ finrank_pos
  have hm : 0 < m := NeZero.pos m
  obtain ⟨inPow,inOne,inMin,_⟩ := stageChildCutoff_spec hm hn
  have inOneQ : (1 : ℚ) ≤ stageChildCutoff m n := by exact_mod_cast inOne
  have base : 1+1/(200*(n : ℝ)) ≤ 4*(A : ℝ)^2 := by
    have nOne : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have aOne : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have p : 1/(200*(n : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [nOne])
    have a := one_le_pow₀ (n := 2) aOne
    linarith
  let I (u : List ℕ) := AscendingRows θ U X (binarySchedule A r) (2+u.length)
  let indices := List.range' 2 (J-1)
  let step j rows := binaryStage m j A (stageCalibration m n J b) (stageQuadricCalibration m n j)
    D₀ T one x X (stageChildCutoff m n) (binarySchedule A r) (binaryRowRead rows) det
  have spec (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ J) (rows : BinaryRows n)
      (inv : AscendingRows θ U X (binarySchedule A r) j rows) := by
    obtain ⟨hP,hΘ,inMax,wide,_⟩ := stageCalibration_bounds (b := b) hm hn (by omega : 1 ≤ j) hi
    obtain ⟨rb,sb,tb,quality⟩ := ascendingCalibration_bounds (b := b) hm hn lo hi
    exact binaryStage_spec_withRaw root B hB D₀ cols short hT one hOne U x hx v₀ lo hX inPow
      inOneQ (by exact_mod_cast inMin) (by exact_mod_cast inMax)
      hA Apow hP hΘ r base rates (grow j lo hi) (advance j lo hi)
      (binaryRowRead rows) det (fun k h => (inv k h).1) (fun k h => by exact_mod_cast (inv k h).2)
      (fun k hk => detGood k (by omega)) (Nat.cast_pos.mpr hb) (fun k hk => detCap k (by omega))
      (D := (4*J+1)*n)
      (by rw [binaryShapeRank_row]; gcongr; omega)
      (fun a _ => Nat.mul_le_mul_right n ((binaryAscent_rankBound a.1).trans (by omega)))
      rb sb wide tb quality (fun _ => ∅) (ε := 0) (by simp) ans
  unfold ascendingTable binaryPass
  apply Alg.Asks.bind
  · refine Alg.Asks.forEachUntil (ans := ans) (l := indices) (f := binaryPassRound (2*·) attempts step)
      (ok := Sum.elim (OnInstance ((4*J+1)*n)) (fun _ => True))
      I (ascendingTable_initial hT one hOne U L Lgood X r Lcap) ?_ ?_
    · intro u j v rows next eq inv o
      obtain ⟨idx,hi⟩ := range'_cut_index_checked eq
      have old : AscendingRows θ U X (binarySchedule A r) j rows := idx.symm ▸ inv
      obtain ⟨answer,before,after⟩ := Alg.out_bind.mp o
      have res := Alg.out_step.mp after
      cases answer with
      | none => contradiction
      | some a =>
        have eq' : next = (⟨2*j,a⟩ :: rows) := Sum.inl.inj res
        subst next
        obtain ⟨good,scale⟩ := (spec j (by omega) hi rows old).1 _ (Alg.out_tries before) a rfl
        have size : 2+(u ++ [j]).length = j+1 := by simp [idx, Nat.add_assoc]
        change AscendingRows θ U X (binarySchedule A r) (2+(u ++ [j]).length) _
        rw [size]
        exact ascendingRows_insert old good scale.le
    · intro u j v rows eq inv
      obtain ⟨idx,hi⟩ := range'_cut_index_checked eq
      exact ((spec j (by omega) hi rows (idx.symm ▸ inv)).2.2.2.tries).bind (fun _ _ => .step)
  · exact fun _ _ => .step

end SubexponentialFiltration
