import SubexponentialFiltration.BinaryAscentOutput
import SubexponentialFiltration.BinaryNormalize
import SubexponentialFiltration.BinaryWeightedBudget

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField PrimeFiltration OneField
open scoped ENNReal

/-- One normalized ascending stage of the written binary recursion. -/
noncomputable def binaryStage [Part3.Apps] [Pow2Rule] {n N : ℕ} (m j A P Θ : ℕ) [NeZero m]
    (D₀ : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n 2) (X Xinner : ℚ)
    (scale : ℕ → ℚ) (row : BinaryRowMajorants n) (det : BinaryDetMajorants n) :
    Alg (WrittenImprovementSig n) (Option (NormalizedRow n ((2*j) • ω 2 1))) :=
  let p := binaryAscentParameters (2*j) A P (X^(2*j)*scale (j-1))
  binaryNormalizeAttempt m T one x ((2*j) • ω 2 1) (X^(2*j)*scale j)
    (binaryAscent m j D₀ T one x row det p.center p.level Θ p.aspect Xinner A p.transverse p.pullback)

private theorem binaryAscentTop_scale {n j : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (row : BinaryRowMajorants n) :
    (binaryAscentTop j T one row).2.2 = (row 2).2.2 * (row (2*j-2)).2.2 := by
  simp [binaryAscentTop,tableWeylMajorantProduct]

set_option maxHeartbeats 3000000 in
theorem binaryStage_spec_withRaw [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {n m j D A P Θ : ℕ} [NeZero m]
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
    {X Xinner : ℚ} (hX : 1 ≤ X) (inPow : IsPow2 Xinner) (inOne : 1 ≤ Xinner)
    (inMin : 4096 * (n : ℝ) * m ≤ Xinner) (inMax : (Xinner : ℝ) ≤ P)
    (hA : 1 ≤ A) (Apow : IsPow2 (A : ℚ)) (hP : 2 ≤ P) (hΘ : Θ ≤ P)
    (hr : ℕ → ℚ)
    (base : 1+1/(200*(n : ℝ)) ≤ 4*(A : ℝ)^2)
    (rates : ∀ k ≥ 2, 1+1/(200*(n : ℝ)) ≤ (hr k : ℝ))
    (grow : ((2*j : ℕ) : ℝ) ≤ binarySchedule A hr (j-1))
    (stepScale : 800*(P : ℝ)^5*(A : ℝ)^2*(binarySchedule A hr (j-1) : ℝ)/√(2*(j : ℝ)) ≤
      binarySchedule A hr j)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (rowGood : ∀ k < j, (U.weylN ((2*k) • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,row (2*k)⟩).2)
    (rowCap : ∀ k < j, ((row (2*k)).2.2 : ℝ) ≤ (X : ℝ)^(2*k)*binarySchedule A hr k)
    (detGood : ∀ k ≤ 2*j, (U.weylN (k • ω 2 2)).IsMajorized (decodeWeylMajorant θ ⟨_,det k⟩).2)
    {Bdet : ℝ} (hBdet : 0 < Bdet) (detCap : ∀ k ≤ 2*j, ((det k).2.2 : ℝ) ≤ Bdet^2)
    (topDim : writtenShapeRank ((2*j) • ω 2 1)*n ≤ D)
    (subDim : ∀ a : AlphaEven binaryInterior (2*j), a ≠ ⊥ → writtenShapeRank a.1.nu*n ≤ D)
    (roundBudget : let C := calculus U binaryInterior j
      4*latticeRoundingTheta (n*m) n C.nZ*(2 : ℝ)^C.t ≤ P)
    (shapeBudget : let C := calculus U binaryInterior j
      32 * periodQuadricErrorFactor (n*m) n C.nZ * (4608*Real.exp 3*(800*(n : ℝ))^5) * Bdet ≤ P)
    (wide : 512*((n*m^2 : ℕ) : ℝ)*(n : ℝ)^2*((Θ : ℝ)+1) ≤ P)
    (tail : let C := calculus U binaryInterior j
      (2 : ℝ)^(2*C.t) * Real.log (80 * (n : ℝ) * C.nZ) *
        (128 * ((n*m^2 : ℕ) : ℝ) * (n : ℝ)^2) * Θ ≤ (P : ℝ)^2)
    (quality : let batch := sketchBatchSize n (3*nZ 2 (2*j)) (tg 2 1) (cLow 2)
      6*tableauRoundCount (writtenShapeRank ((2*j) • ω 2 1)) (cLow 2)*batch^2 + 1 ≤ Θ)
    (laws : Laws (writtenPlaneSig n)) {ε : ℝ}
    (child : ∀ t : Fin n → ℚ,
      let p := binaryAscentParameters (2*j) A P (X^(2*j)*binarySchedule A hr (j-1))
      ∀ (aspect : IsPow2 (p.aspect : ℚ)),
      let w : WrittenShearQuery n := (p.aspect,t,Xinner)
      let plane := decodeShear θ w ⟨aspect,inPow,inOne⟩
      (¬ ∃ Y, plane.IsLine Y) → ∀ μ ∈ laws w,
        μ.prob {answer | ¬ answer.elim (fun H => plane.IsForm A (H.map θ.equivFun.symm))
          (fun _ => False)} ≤ ε)
    (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let ν := (2*j) • ω 2 1
    let run := binaryStage m j A P Θ D₀ T one x X Xinner (binarySchedule A hr) row det
    run.Sure ans (fun out => ∀ form ∈ out,
      (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,form⟩).2 ∧
      form.2.2 = X^(2*j)*binarySchedule A hr j) ∧
    ((∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X/2) →
      run.prob (gauss.add laws) (· = none) ≤ 3/4 + .ofReal ε) ∧
    let a := binaryAscentParameters (2*j) A P (X^(2*j)*binarySchedule A hr (j-1))
    (binaryAscent m j D₀ T one x row det a.center a.level Θ a.aspect Xinner A a.transverse a.pullback).Sure ans
      (fun out => ∀ f ∈ out,
        (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,f⟩).2) ∧
    run.Asks ans (Sum.elim (OnInstance D) (fun _ => True)) := by
  classical
  intro ν run
  let C := calculus U binaryInterior j
  let S := binarySchedule A hr
  let Uq := X^(2*j)*S (j-1)
  let p := binaryAscentParameters (2*j) A P Uq
  let target := X^(2*j)*S j
  let raw := binaryAscent m j D₀ T one x row det p.center p.level Θ p.aspect Xinner A p.transverse p.pullback
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have np : 0 < n := dim ▸ finrank_pos
  have nOne : 1 ≤ n := Nat.succ_le_iff.mpr np
  have sp : (0 : ℝ) < S (j-1) := lt_of_lt_of_le (by positivity) grow
  have xp : 0 < X := zero_lt_one.trans_le hX
  have Upos : 0 < Uq := mul_pos (pow_pos xp _) (Rat.cast_pos.mp sp)
  obtain ⟨Rbig, aspect, lp, ip, tp, ilo, tlo, width, outScale⟩ :=
    binaryAscentParameters_spec (show 4 ≤ 2*j by omega) hA hP Apow Upos inMax
      (by exact_mod_cast hΘ) wide
  have r₁ : (1 : ℝ) ≤ p.aspect := by exact_mod_cast Rbig.le
  have d₁ : (1 : ℝ) ≤ (n*m^2 : ℕ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr (Nat.mul_pos np (pow_pos (NeZero.pos m) _)))
  obtain ⟨hc,hc₁,coef,axis⟩ := ascent_scale_separation (show (1 : ℝ) ≤ n by exact_mod_cast nOne)
    d₁ (show (0 : ℝ) ≤ (Θ : ℚ) by positivity) (Rat.cast_pos.mpr lp) (Rat.cast_pos.mpr ip) r₁ width
  have vars : (primePowerShearVariance (n*m^2) n : ℝ) = 256*((n*m^2 : ℕ) : ℝ)*n := by
    unfold primePowerShearVariance
    push_cast
    ring
  have axis' : ((128*(finrank ℚ F*m^2)*finrank ℚ F : ℕ) : ℝ) *
      (((Θ : ℚ)*p.level : ℚ) : ℝ)/((3/4 : ℝ)*p.center)^2 +
      (primePowerShearVariance (finrank ℚ F*m^2) (finrank ℚ F) : ℝ)*((p.level/p.center^2 : ℚ) : ℝ)/2 ≤
      1/(finrank ℚ F*((p.aspect : ℚ) : ℝ)^2) := by
    rw [dim,vars]
    push_cast
    simpa using axis
  have lamEq : (p.level : ℝ) = 2*(P : ℝ)^2*(Uq : ℝ)/(2*(j : ℝ)) := by
    dsimp only [p,binaryAscentParameters]
    push_cast
    ring
  have level : ((2*j : ℕ) : ℝ)*(Real.log (X : ℝ)/2) ≤ Real.log ((p.level : ℝ)/2)/2 := by
    rw [← mul_div_assoc, ← Real.log_pow]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Real.log_le_log (pow_pos (Rat.cast_pos.mpr xp) _)
    have pOne : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
    have sOne : (1 : ℝ) ≤ (S (j-1) : ℝ)/(2*(j : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).2
      simpa [S] using grow
    rw [lamEq]
    calc
      _ = (1 * 1) * (X : ℝ)^(2*j) := by ring
      _ ≤ ((P : ℝ)^2 * ((S (j-1) : ℝ)/(2*(j : ℝ)))) * (X : ℝ)^(2*j) := by
        gcongr
        exact one_le_pow₀ pOne
      _ = _ := by
        dsimp only [Uq]
        push_cast
        ring
  have rowPos k (lt : k < j) : (0 : ℝ) ≤ (row (2*k)).2.2 := Rat.cast_nonneg.mpr (rowGood k lt).s_pos.le
  have weighted := binaryWeightedBudget nOne U T one row det hj (by exact_mod_cast hX : (1 : ℝ) ≤ X) hBdet.le base rates
    (fun k hk => ⟨rowPos k hk,rowCap k hk⟩) detCap
  let coefW := 4608*Real.exp 3*(800*(n : ℝ))^5
  let μ := coefW*(Bdet*(Uq : ℝ))/(2*(j : ℝ))
  have muPos : 0 < μ := by dsimp [μ,coefW]; positivity
  have weight' : ∑ a with a ≠ ⊥, (C.w a : ℝ) * √((binaryAscendComponent T one row det a.1).2.2 : ℝ) ≤ μ := by
    simpa only [C,μ,coefW,Uq,Rat.cast_mul,Rat.cast_pow] using weighted
  have sb : 32*periodQuadricErrorFactor (n*m) (finrank ℚ F) C.nZ*μ ≤ (p.level : ℝ) := by
    rw [dim,lamEq]
    have eq : 32*periodQuadricErrorFactor (n*m) n C.nZ*μ =
        (32*periodQuadricErrorFactor (n*m) n C.nZ*coefW*Bdet*(Uq : ℝ))/(2*(j : ℝ)) := by
      dsimp only [μ]
      ring
    rw [eq]
    apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ 2*(j : ℝ))
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
    calc
      (32*periodQuadricErrorFactor (n*m) n C.nZ*coefW*Bdet)*(Uq : ℝ) ≤ (P : ℝ)*(Uq : ℝ) := mul_le_mul_of_nonneg_right shapeBudget (Rat.cast_nonneg.mpr Upos.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hP1) (Nat.cast_nonneg (α := ℝ) P)]) (by positivity)
  have top : ((binaryAscentTop j T one row).2.2 : ℝ) ≤ 4*(A : ℝ)^2*Uq := by
    rw [binaryAscentTop_scale, show 2*j-2 = 2*(j-1) by omega, Rat.cast_mul]
    have r2 := rowCap 1 (by omega)
    have rj := rowCap (j-1) (by omega)
    have prod := mul_le_mul r2 rj (rowPos (j-1) (by omega)) ((rowPos 1 (by omega)).trans r2)
    refine prod.trans_eq ?_
    dsimp only [Uq,S,binarySchedule]
    push_cast
    rw [show 2*j = 2+2*(j-1) by omega, pow_add]
    ring
  have rb : latticeRoundingTheta (n*m) (finrank ℚ F) C.nZ *
        √((binaryAscentTop j T one row).2.2 : ℝ) * (2 : ℝ)^C.t ≤ (p.center/4 : ℚ) := by
    rw [dim,Rat.cast_div,Rat.cast_ofNat]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    calc
      _ = (4*latticeRoundingTheta (n*m) n C.nZ*(2 : ℝ)^C.t)*
        √((binaryAscentTop j T one row).2.2 : ℝ) := by ring
      _ ≤ (P : ℝ)*√(4*(A : ℝ)^2*Uq) :=
        mul_le_mul roundBudget (Real.sqrt_le_sqrt top) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ ≤ _ := ilo
  have tb : Real.log (80 * (finrank ℚ F : ℝ) * C.nZ) *
        (128 * ((finrank ℚ F*m^2 : ℕ) : ℝ) * (finrank ℚ F : ℝ)^2 * (((Θ : ℚ)*p.level : ℚ) : ℝ)) ≤
        ((p.transverse : ℝ)/2^C.t)^2 := by
    rw [dim, div_pow, ← pow_mul]
    apply (le_div_iff₀ (by positivity)).2
    push_cast
    have tail' : (2 : ℝ)^(2*C.t) * Real.log (80 * (n : ℝ) * C.nZ) *
        (128 * ((n*m^2 : ℕ) : ℝ) * (n : ℝ)^2) * Θ ≤ (P : ℝ)^2 := tail
    push_cast at tail'
    have bound := mul_le_mul_of_nonneg_right tail' (show (0 : ℝ) ≤ p.level by exact_mod_cast lp.le)
    have trans := pow_le_pow_left₀ (show 0 ≤ (P : ℝ)*√(p.level : ℝ) by positivity) tlo 2
    rw [mul_pow,Real.sq_sqrt (Rat.cast_nonneg.mpr lp.le)] at trans
    convert bound.trans trans using 1
    · rw [Nat.mul_comm 2 C.t]
      ring
  have short' (v : Place F) : ∑ i, |v (θ i)| ≤ ((n*m : ℕ) : ℝ) := calc
    _ ≤ ∑ _i : Fin n, (m : ℝ) := Finset.sum_le_sum (fun i _ => hB i ▸ short v i)
    _ = _ := by simp
  have spec (ans : AllowedAnswers (WrittenImprovementSig n)) :=
    binaryAscent_spec_withAsks root B hB D₀ cols short hT one hOne U x hx v₀ hj row det
      (fun k lt he => by obtain ⟨l, h⟩ := he; rw [show k=2*l by omega]; exact rowGood l (by omega))
      detGood topDim subDim ip lp tp Rbig aspect inPow inOne (dim.symm ▸ inMin)
      (by exact_mod_cast hA) muPos weight' rb sb quality level (by exact_mod_cast hc)
      (by exact_mod_cast hc₁) (by apply (Rat.cast_le (K := ℝ)).mp; push_cast; exact coef) le_rfl axis' tb laws (fun t => child t aspect) ans
  refine ⟨binaryNormalizeAttempt_sound hT one hOne short' x U hx v₀ ν target raw ans (spec ans).1,
    ?_, (spec ans).1, ?_⟩
  swap
  · unfold run binaryStage binaryNormalizeAttempt
    exact (spec ans).2.2.bind (fun _ _ => .step)
  intro promise
  refine (binaryNormalizeAttempt_prob T one x ν target raw (gauss.add laws) ?_).trans
    ((spec (gauss.add laws).ans).2.1 promise)
  intro f out
  have scale := binaryAscent_scale out
  rw [scale]
  apply (Rat.cast_le (K := ℝ)).mp
  change ((4*(3*((Θ : ℚ)*p.level)+3*(3/2*(A : ℚ)*Xinner)*p.pullback) : ℚ) : ℝ) ≤
    ((X^(2*j)*S j : ℚ) : ℝ)
  push_cast
  have outScale' : 3*((Θ : ℝ)*p.level)+3*(3/2*(A : ℝ)*Xinner)*p.pullback ≤
      200*(P : ℝ)^5*(A : ℝ)^2*(Uq : ℝ)/√((2*j : ℕ) : ℝ) := by
    push_cast at outScale
    simp only [mul_assoc] at outScale ⊢
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using outScale
  have h := mul_le_mul_of_nonneg_left outScale' (show (0 : ℝ) ≤ 4 by norm_num)
  calc
    _ ≤ 4*(200*(P : ℝ)^5*(A : ℝ)^2*(Uq : ℝ)/√((2*j : ℕ) : ℝ)) := h
    _ = (X : ℝ)^(2*j)*(800*(P : ℝ)^5*(A : ℝ)^2*(S (j-1) : ℝ)/√(2*(j : ℝ))) := by
      dsimp only [Uq]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left stepScale (by positivity)

set_option maxHeartbeats 3000000 in
theorem binaryStage_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {n m j D A P Θ : ℕ} [NeZero m]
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
    {X Xinner : ℚ} (hX : 1 ≤ X) (inPow : IsPow2 Xinner) (inOne : 1 ≤ Xinner)
    (inMin : 4096 * (n : ℝ) * m ≤ Xinner) (inMax : (Xinner : ℝ) ≤ P)
    (hA : 1 ≤ A) (Apow : IsPow2 (A : ℚ)) (hP : 2 ≤ P) (hΘ : Θ ≤ P)
    (hr : ℕ → ℚ)
    (base : 1+1/(200*(n : ℝ)) ≤ 4*(A : ℝ)^2)
    (rates : ∀ k ≥ 2, 1+1/(200*(n : ℝ)) ≤ (hr k : ℝ))
    (grow : ((2*j : ℕ) : ℝ) ≤ binarySchedule A hr (j-1))
    (stepScale : 800*(P : ℝ)^5*(A : ℝ)^2*(binarySchedule A hr (j-1) : ℝ)/√(2*(j : ℝ)) ≤
      binarySchedule A hr j)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (rowGood : ∀ k < j, (U.weylN ((2*k) • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,row (2*k)⟩).2)
    (rowCap : ∀ k < j, ((row (2*k)).2.2 : ℝ) ≤ (X : ℝ)^(2*k)*binarySchedule A hr k)
    (detGood : ∀ k ≤ 2*j, (U.weylN (k • ω 2 2)).IsMajorized (decodeWeylMajorant θ ⟨_,det k⟩).2)
    {Bdet : ℝ} (hBdet : 0 < Bdet) (detCap : ∀ k ≤ 2*j, ((det k).2.2 : ℝ) ≤ Bdet^2)
    (topDim : writtenShapeRank ((2*j) • ω 2 1)*n ≤ D)
    (subDim : ∀ a : AlphaEven binaryInterior (2*j), a ≠ ⊥ → writtenShapeRank a.1.nu*n ≤ D)
    (roundBudget : let C := calculus U binaryInterior j
      4*latticeRoundingTheta (n*m) n C.nZ*(2 : ℝ)^C.t ≤ P)
    (shapeBudget : let C := calculus U binaryInterior j
      32 * periodQuadricErrorFactor (n*m) n C.nZ * (4608*Real.exp 3*(800*(n : ℝ))^5) * Bdet ≤ P)
    (wide : 512*((n*m^2 : ℕ) : ℝ)*(n : ℝ)^2*((Θ : ℝ)+1) ≤ P)
    (tail : let C := calculus U binaryInterior j
      (2 : ℝ)^(2*C.t) * Real.log (80 * (n : ℝ) * C.nZ) *
        (128 * ((n*m^2 : ℕ) : ℝ) * (n : ℝ)^2) * Θ ≤ (P : ℝ)^2)
    (quality : let batch := sketchBatchSize n (3*nZ 2 (2*j)) (tg 2 1) (cLow 2)
      6*tableauRoundCount (writtenShapeRank ((2*j) • ω 2 1)) (cLow 2)*batch^2 + 1 ≤ Θ)
    (laws : Laws (writtenPlaneSig n)) {ε : ℝ}
    (child : ∀ t : Fin n → ℚ,
      let p := binaryAscentParameters (2*j) A P (X^(2*j)*binarySchedule A hr (j-1))
      ∀ (aspect : IsPow2 (p.aspect : ℚ)),
      let w : WrittenShearQuery n := (p.aspect,t,Xinner)
      let plane := decodeShear θ w ⟨aspect,inPow,inOne⟩
      (¬ ∃ Y, plane.IsLine Y) → ∀ μ ∈ laws w,
        μ.prob {answer | ¬ answer.elim (fun H => plane.IsForm A (H.map θ.equivFun.symm))
          (fun _ => False)} ≤ ε)
    (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let ν := (2*j) • ω 2 1
    let run := binaryStage m j A P Θ D₀ T one x X Xinner (binarySchedule A hr) row det
    run.Sure ans (fun out => ∀ form ∈ out,
      (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,form⟩).2 ∧
      form.2.2 = X^(2*j)*binarySchedule A hr j) ∧
    ((∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X/2) →
      run.prob (gauss.add laws) (· = none) ≤ 3/4 + .ofReal ε) := by
  have spec := binaryStage_spec_withRaw root B hB D₀ cols short hT one hOne U x hx v₀ hj
    hX inPow inOne inMin inMax hA Apow hP hΘ hr base rates grow stepScale row det rowGood rowCap
    detGood hBdet detCap topDim subDim roundBudget shapeBudget wide tail quality laws child ans
  exact ⟨spec.1,spec.2.1⟩

end SubexponentialFiltration
