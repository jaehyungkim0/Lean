import SubexponentialFiltration.AscendingCalibration

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
theorem calibratedAscendingTable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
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
    (v₀ : Place F) (hJ : 1 ≤ J) (hA : 1 ≤ A) (Apow : IsPow2 (A : ℚ)) (hb : 0 < b)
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
    (laws : Laws (writtenPlaneSig n)) {ε : ℝ}
    (child : ∀ j, 2 ≤ j → j ≤ J → ∀ t : Fin n → ℚ,
      let p := binaryAscentParameters (2*j) A (stageCalibration m n J b)
        (X^(2*j)*binarySchedule A r (j-1))
      ∀ (hw : ValidShear (p.aspect,t,stageChildCutoff m n)),
      let w : WrittenShearQuery n := (p.aspect,t,stageChildCutoff m n)
      let plane := decodeShear θ w hw
      (¬ ∃ Y, plane.IsLine Y) → ∀ μ ∈ laws w,
        μ.prob {answer | ¬ answer.elim (fun H => plane.IsForm A (H.map θ.equivFun.symm))
          (fun _ => False)} ≤ ε)
    (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let run := ascendingTable m J A (stageCalibration m n J b) attempts (stageQuadricCalibration m n)
      D₀ T one x X (stageChildCutoff m n) r (binaryInitialRows T one L) det
    run.Sure ans (fun out => ∀ rows ∈ out, AscendingRows θ U X (binarySchedule A r) (J+1) rows) ∧
    ((∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X/2) →
      run.prob (gauss.add laws) (· = none) ≤ (J-1 : ℕ)*(3/4+.ofReal ε)^attempts) := by
  intro run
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
  apply ascendingTable_spec _ hJ θ U D₀ T one x X _ r _ det
    (ascendingTable_initial hT one hOne U L Lgood X r Lcap) ans (gauss.add laws) _
  intro j hj hi rows hr
  obtain ⟨hP, hΘ, inMax, wide,_⟩ := stageCalibration_bounds (b := b) hm hn (by omega : 1 ≤ j) hi
  obtain ⟨rb,sb,tb,quality⟩ := ascendingCalibration_bounds (b := b) hm hn hj hi
  have spec (answers : AllowedAnswers (WrittenImprovementSig n)) :=
    binaryStage_spec root B hB D₀ cols short hT one hOne U x hx v₀ hj hX inPow
      inOneQ (by exact_mod_cast inMin) (by exact_mod_cast inMax)
      hA Apow hP hΘ r base rates (grow j hj hi) (advance j hj hi)
      (binaryRowRead rows) det (fun k h => (hr k h).1) (fun k h => by exact_mod_cast (hr k h).2)
      (fun k hk => detGood k (by omega)) (Nat.cast_pos.mpr hb) (fun k hk => detCap k (by omega))
      (D := (4*j+1)*n)
      (by rw [binaryShapeRank_row]; gcongr; omega)
      (fun a _ => Nat.mul_le_mul_right n (binaryAscent_rankBound a.1))
      rb sb wide tb quality laws (fun t aspect => child j hj hi t ⟨aspect,inPow,inOneQ⟩) answers
  exact ⟨fun a => (spec a).1,(spec (gauss.add laws).ans).2⟩

end SubexponentialFiltration
