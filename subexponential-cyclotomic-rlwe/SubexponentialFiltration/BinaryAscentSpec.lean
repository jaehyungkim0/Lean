import SubexponentialFiltration.BinaryAscent
import SubexponentialFiltration.StageCalibration
import SubexponentialFiltration.PreparedAscent
import SubexponentialFiltration.PreparedAscentAsks

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField PrimeFiltration OneField
open scoped ENNReal

set_option maxHeartbeats 3500000 in
/-- The written binary stage composes the real quadric computation, sharp
basis, and independently parametrized free-plane call. Its successful
outputs are always integral majorants. The line-degree promise is used
only for the failure bound. -/
theorem binaryAscent_spec_withAsks [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {n m j D Θ : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice n 2) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hj : 2 ≤ j)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (rowGood : ∀ k < 2*j, Even k → (U.weylN (k • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,row k⟩).2)
    (detGood : ∀ k ≤ 2*j, (U.weylN (k • ω 2 2)).IsMajorized (decodeWeylMajorant θ ⟨_,det k⟩).2)
    (topDim : writtenShapeRank ((2*j) • ω 2 1)*n ≤ D)
    (subDim : ∀ a : AlphaEven binaryInterior (2*j), a ≠ ⊥ → writtenShapeRank a.1.nu*n ≤ D)
    {I lam X A ρ b : ℚ} (hI : 0 < I) (hLam : 0 < lam) (hρ : 0 < ρ)
    {R : ℕ} (hR : 1 < R) (aspect : IsPow2 (R : ℚ)) (cutoff : IsPow2 X) (Xone : 1 ≤ X)
    (hX : 4096 * (finrank ℚ F : ℝ) * m ≤ (X : ℝ)) (hA : 1 ≤ A)
    {μ : ℝ} (hμ : 0 < μ)
    (weighted : let C := calculus U binaryInterior j
      ∑ a with a ≠ ⊥, (C.w a : ℝ) * Real.sqrt (binaryAscendComponent T one row det a.1).2.2 ≤ μ)
    (refBudget : let C := calculus U binaryInterior j
      latticeRoundingTheta (n*m) (finrank ℚ F) C.nZ *
        Real.sqrt (binaryAscentTop j T one row).2.2 * (2 : ℝ)^C.t ≤ (I/4 : ℚ))
    (shapeBudget : let C := calculus U binaryInterior j
      32 * periodQuadricErrorFactor (n*m) (finrank ℚ F) C.nZ * μ ≤ (lam : ℝ))
    (quality : let batch := sketchBatchSize n (3*nZ 2 (2*j)) (tg 2 1) (cLow 2)
      6*tableauRoundCount (writtenShapeRank ((2*j) • ω 2 1)) (cLow 2)*batch^2 + 1 ≤ Θ)
    {a : ℝ} (level : (2*j : ℕ) * a ≤ Real.log ((lam : ℝ)/2)/2)
    (hc : 0 < lam/I^2) (hc₁ : lam/I^2 ≤ 1) (coef : lam/I^2 ≤ 2/9*(1/(R : ℚ)))
    (norm : (R : ℚ)*ρ^2+(5/4*I)^2/R ≤ b)
    (axisBudget : let d := finrank ℚ F*m^2
      ((128*d*finrank ℚ F : ℕ) : ℝ) * (((Θ : ℚ)*lam : ℚ) : ℝ) / ((3/4 : ℝ) * I)^2 +
        (primePowerShearVariance d (finrank ℚ F) : ℝ)*((lam/I^2 : ℚ) : ℝ)/2 ≤
        1/(finrank ℚ F*((R : ℚ) : ℝ)^2))
    (tailBudget : let C := calculus U binaryInterior j
      Real.log (80 * (finrank ℚ F : ℝ) * C.nZ) *
        (128 * ((finrank ℚ F*m^2 : ℕ) : ℝ) * (finrank ℚ F : ℝ)^2 * (((Θ : ℚ)*lam : ℚ) : ℝ)) ≤
        ((ρ : ℝ)/2^C.t)^2)
    (laws : Laws (writtenPlaneSig n)) {ε : ℝ}
    (child : ∀ t : Fin n → ℚ,
      let w : WrittenShearQuery n := (R,t,X)
      let plane := decodeShear θ w ⟨aspect,cutoff,Xone⟩
      (¬ ∃ Y, plane.IsLine Y) → ∀ μ ∈ laws w,
        μ.prob {answer | ¬ answer.elim (fun H => plane.IsForm A (H.map θ.equivFun.symm))
          (fun _ => False)} ≤ ε)
    (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let ν := (2*j) • ω 2 1
    let run := binaryAscent m j D₀ T one x row det I lam Θ R X A ρ b
    run.Sure ans (fun out => ∀ form ∈ out,
      (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,form⟩).2) ∧
    ((∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ a) →
      run.prob (gauss.add laws) (· = none) ≤ 3/4 + .ofReal ε) ∧
    run.Asks ans ((OnInstance D) ⊕ᵥ fun _ => True) := by
  classical
  intro ν run
  let C := calculus U binaryInterior j
  let e := Enumeration.equiv (SST ν)
  let f := Enumeration.equiv (SST (j • ω 2 1))
  let part (a : AlphaEven binaryInterior (2*j)) := Enumeration.equiv (SST a.1.nu)
  let top := binaryAscentTop j T one row
  let childForm (a : AlphaEven binaryInterior (2*j)) := binaryAscendComponent T one row det a.1
  let major₀ := (decodeWeylMajorant θ ⟨ν,top⟩).2
  let major (a : AlphaEven binaryInterior (2*j)) := (decodeWeylMajorant θ ⟨a.1.nu,childForm a⟩).2
  let prep := independentQuadric m D₀ T one x e f part top.1 top.2.1 I lam
    (fun a => ((childForm a).1,(childForm a).2.1)) (fun a => (childForm a).2.2)
  let Z := binarySharpBasis j T one x
  have he : IsZBasis (sharpMod (reindexNLat C.L e).carrierModule)
      (fun i t => θ.equivFun.symm (Z i t)) :=
    primePowerWeylSharpBasis_decode hT B hB x U hx ν e
  have good₀ : C.L.IsMajorized major₀ :=
    (binaryAscentTop_spec hT one hOne U (show 1 ≤ j by omega) row
      (rowGood 2 (by omega) ⟨1,rfl⟩) (rowGood (2*j-2) (by omega) ⟨j-1,by omega⟩)).1
  have good (a : AlphaEven binaryInterior (2*j)) (ne : a ≠ ⊥) :
      (C.fil.L a).IsMajorized (major a) := by
    have s := (valid_calculus U binaryInterior j hj).size_lt_two a
    have lower : 2 ≤ a.1.size := by
      by_contra! lt
      exact ne (s.1 lt)
    exact (binaryAscendComponent_spec hT one hOne U row det a.1
      (rowGood _ (by omega) (by
        obtain ⟨t, ht⟩ := a.2
        exact ⟨j-t, by omega⟩)) (detGood _ (binaryShape_size_le a.1))).1
  have decode {ν : Shape 2} (v : WrittenNormalizedMajorant n (writtenShapeRank ν))
      :
      let e := Enumeration.equiv (SST ν)
      v.1.map θ.equivFun.symm = (decodeWeylMajorant θ ⟨ν,v⟩).2.φ.submatrix e e ∧
      v.2.1.map θ.equivFun.symm = (decodeWeylMajorant θ ⟨ν,v⟩).2.G.submatrix e e := by
    intro e
    constructor <;> ext i t <;> simp [decodeWeylMajorant,decodeTableauForm,e]
  have prepared (answers : AllowedAnswers SamplingAndCoins) :=
    independentQuadric_spec (Θ := Θ) root B hB D₀ cols short hT one hOne x U hx v₀ hj
      e f part top.1 top.2.1 major₀ (fun a => ((childForm a).1,(childForm a).2.1)) major
      hI hLam hμ good₀ good (decode top).1 (decode top).2
      (fun a _ => (decode (childForm a)).1) (fun a _ => (decode (childForm a)).2)
      topDim subDim weighted refBudget shapeBudget quality answers
  have short' (v : Place F) : ∑ i, |v (θ i)| ≤ ((n*m : ℕ) : ℝ) :=
    calc
      _ ≤ ∑ _i : Fin n, (m : ℝ) := Finset.sum_le_sum (fun i _ => hB i ▸ short v i)
      _ = _ := by simp
  let r := writtenShapeRank ν
  let Prepared := (Fin r → Fin n → ℚ) × WrittenCovariance (n := n) (r := r) ×
    WrittenCovariance (n := n) (r := r)
  let next (q : Prepared) :=
    independentAscentTrial m R X A (Θ*lam) b T one Z
      (rationalTableauFlagLift e f) (ρ • tableWrittenWeylMetric T one x.2 (j • ω 2 1) f) q.2.1 q.2.2 q.1
  have stage (answers : AllowedAnswers (WrittenImprovementSig n)) (q : Prepared) (p : PeriodQuadricResult C Θ lam I (fun t => θ.equivFun.symm (q.1 (e.symm t)))
      (decodeTableauForm θ e q.2.1) (decodeTableauForm θ e q.2.2)) :=
    preparedAscent_spec root hT one hOne B hB short' x U hx v₀ binaryInterior rfl hj
      e f Z he q.2.1 q.2.2 q.1 hR aspect cutoff Xone hX hA hLam hI hρ p
      level hc hc₁ coef norm axisBudget tailBudget laws (fun S => child S.2.2) answers
  refine ⟨?_,?_,?_⟩
  · intro out ho form hf
    have outSome : run.Out ans (some form) := Option.mem_def.mp hf ▸ ho
    obtain ⟨q,hq,done⟩ := Alg.out_andThen.mp outSome
    have hq' := (prepared (fun z => ans (.inl z))).1.sure _ (Alg.out_inl.mp hq) q rfl
    exact (stage ans q hq').1 _ done form rfl
  · intro promise
    have first : prep.inl.prob (gauss.add laws) (· = none) ≤ 1/2 := by
      rw [Alg.prob_inl]
      exact (prepared gauss.ans).2
    have last q (out : prep.inl.Out (gauss.add laws).ans (some q)) :
        (next q).prob (gauss.add laws) (· = none) ≤ 1/4 + .ofReal ε := by
      have hq := (prepared gauss.ans).1.sure _ (Alg.out_inl.mp out) q rfl
      exact (stage (gauss.add laws).ans q hq).2 promise
    have bound : (1/2 + 1/4 : ℝ≥0∞) = 3/4 := by
      have ofr (k d : ℕ) (hd : 0 < d) : ENNReal.ofReal ((k : ℝ)/d) = (k : ℝ≥0∞)/d := by
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hd), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      have e12 : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by simp
      have e14 : ENNReal.ofReal (1/4 : ℝ) = (1/4 : ℝ≥0∞) := by simp
      have e34 : ENNReal.ofReal (3/4 : ℝ) = (3/4 : ℝ≥0∞) := by simpa using ofr 3 4 (by decide)
      rw [← e12, ← e14, ← e34, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      norm_num
    exact (Alg.prob_andThen first last).trans_eq (by rw [← add_assoc,bound])

  · change (prep.inl.andThen next).Asks ans ((OnInstance D) ⊕ᵥ fun _ => True)
    refine Alg.Asks.andThen (Alg.Asks.inl (prepared (fun z => ans (.inl z))).1.asks) ?_
    intro q out
    have good := (prepared (fun z => ans (.inl z))).1.sure _ (Alg.out_inl.mp out) q rfl
    have pos : 1 ≤ r*n := by
      have dim : n = finrank ℚ F := by simpa using (finrank_eq_card_basis θ).symm
      change 1 ≤ writtenShapeRank ((2*j) • ω 2 1)*n
      rw [binaryShapeRank_row,dim]
      exact Nat.succ_le_of_lt (Nat.mul_pos (by omega) finrank_pos)
    have asking := preparedAscent_asks (X := X) (A := A) (ρ := ρ) (b := b) root hT one hOne x U binaryInterior hj e f Z he
      q.2.1 q.2.2 q.1 hR hI good hc.le hc₁ axisBudget ans pos
    exact asking.mono (fun z valid => by
      cases z with
      | inl z =>
        cases z with
        | inl z => exact ⟨valid.1,valid.2.1,valid.2.2.trans topDim⟩
        | inr _ => trivial
      | inr _ => trivial)

set_option maxHeartbeats 2400000 in
/-- The written binary stage composes the real quadric computation, sharp
basis, and independently parametrized free-plane call. Its successful
outputs are always integral majorants. The line-degree promise is used
only for the failure bound. -/
theorem binaryAscent_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {n m j D Θ : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice n 2) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hj : 2 ≤ j)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (rowGood : ∀ k < 2*j, Even k → (U.weylN (k • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,row k⟩).2)
    (detGood : ∀ k ≤ 2*j, (U.weylN (k • ω 2 2)).IsMajorized (decodeWeylMajorant θ ⟨_,det k⟩).2)
    (topDim : writtenShapeRank ((2*j) • ω 2 1)*n ≤ D)
    (subDim : ∀ a : AlphaEven binaryInterior (2*j), a ≠ ⊥ → writtenShapeRank a.1.nu*n ≤ D)
    {I lam X A ρ b : ℚ} (hI : 0 < I) (hLam : 0 < lam) (hρ : 0 < ρ)
    {R : ℕ} (hR : 1 < R) (aspect : IsPow2 (R : ℚ)) (cutoff : IsPow2 X) (Xone : 1 ≤ X)
    (hX : 4096 * (finrank ℚ F : ℝ) * m ≤ (X : ℝ)) (hA : 1 ≤ A)
    {μ : ℝ} (hμ : 0 < μ)
    (weighted : let C := calculus U binaryInterior j
      ∑ a with a ≠ ⊥, (C.w a : ℝ) * Real.sqrt (binaryAscendComponent T one row det a.1).2.2 ≤ μ)
    (refBudget : let C := calculus U binaryInterior j
      latticeRoundingTheta (n*m) (finrank ℚ F) C.nZ *
        Real.sqrt (binaryAscentTop j T one row).2.2 * (2 : ℝ)^C.t ≤ (I/4 : ℚ))
    (shapeBudget : let C := calculus U binaryInterior j
      32 * periodQuadricErrorFactor (n*m) (finrank ℚ F) C.nZ * μ ≤ (lam : ℝ))
    (quality : let batch := sketchBatchSize n (3*nZ 2 (2*j)) (tg 2 1) (cLow 2)
      6*tableauRoundCount (writtenShapeRank ((2*j) • ω 2 1)) (cLow 2)*batch^2 + 1 ≤ Θ)
    {a : ℝ} (level : (2*j : ℕ) * a ≤ Real.log ((lam : ℝ)/2)/2)
    (hc : 0 < lam/I^2) (hc₁ : lam/I^2 ≤ 1) (coef : lam/I^2 ≤ 2/9*(1/(R : ℚ)))
    (norm : (R : ℚ)*ρ^2+(5/4*I)^2/R ≤ b)
    (axisBudget : let d := finrank ℚ F*m^2
      ((128*d*finrank ℚ F : ℕ) : ℝ) * (((Θ : ℚ)*lam : ℚ) : ℝ) / ((3/4 : ℝ) * I)^2 +
        (primePowerShearVariance d (finrank ℚ F) : ℝ)*((lam/I^2 : ℚ) : ℝ)/2 ≤
        1/(finrank ℚ F*((R : ℚ) : ℝ)^2))
    (tailBudget : let C := calculus U binaryInterior j
      Real.log (80 * (finrank ℚ F : ℝ) * C.nZ) *
        (128 * ((finrank ℚ F*m^2 : ℕ) : ℝ) * (finrank ℚ F : ℝ)^2 * (((Θ : ℚ)*lam : ℚ) : ℝ)) ≤
        ((ρ : ℝ)/2^C.t)^2)
    (laws : Laws (writtenPlaneSig n)) {ε : ℝ}
    (child : ∀ t : Fin n → ℚ,
      let w : WrittenShearQuery n := (R,t,X)
      let plane := decodeShear θ w ⟨aspect,cutoff,Xone⟩
      (¬ ∃ Y, plane.IsLine Y) → ∀ μ ∈ laws w,
        μ.prob {answer | ¬ answer.elim (fun H => plane.IsForm A (H.map θ.equivFun.symm))
          (fun _ => False)} ≤ ε)
    (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let ν := (2*j) • ω 2 1
    let run := binaryAscent m j D₀ T one x row det I lam Θ R X A ρ b
    run.Sure ans (fun out => ∀ form ∈ out,
      (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,form⟩).2) ∧
    ((∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ a) →
      run.prob (gauss.add laws) (· = none) ≤ 3/4 + .ofReal ε) := by
  have h := binaryAscent_spec_withAsks root B hB D₀ cols short hT one hOne U x hx v₀ hj row det
    rowGood detGood topDim subDim hI hLam hρ hR aspect cutoff Xone hX hA hμ weighted refBudget
    shapeBudget quality level hc hc₁ coef norm axisBudget tailBudget laws child ans
  exact ⟨h.1,h.2.1⟩

end SubexponentialFiltration
