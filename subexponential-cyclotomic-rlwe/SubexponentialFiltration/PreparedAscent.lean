import SubexponentialFiltration.AscentTransverse
import SubexponentialFiltration.AscentSound
import SubexponentialFiltration.AscentProbability

namespace SubexponentialFiltration

open QL QL.P01 QL.Square QL.Descent Matrix Module NumberField PrimeFiltration OneField
open scoped ENNReal MatrixOrder

set_option maxHeartbeats 2400000 in
/-- One actual ascent attempt on a prepared quadric. Under the line and
scale bounds the sampler and transverse check contribute at most (1/4)
to the failure probability. Any accepted reply gives an integral
majorized form for the tensor step. -/
theorem preparedAscent_spec {m n r u δ g j D : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (root : IsPrimitiveRoot ζ m) (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ v : Place F, ∑ i, |v (θ i)| ≤ ((n*m : ℕ) : ℝ))
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hg : g ∈ Set.Ioo 0 δ) (gOne : g = 1) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • Shape.ω δ g)) (f : Fin u ≃ SST (j • Shape.ω δ g))
    (Z : Fin D → Fin r → Fin n → ℚ)
    (he : IsZBasis (sharpMod (reindexNLat (calculus U hg j).L e).carrierModule)
      (fun i a => θ.equivFun.symm (Z i a)))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {R : ℕ} (hR : 1 < R) {X A Θ lam I ρ b : ℚ}
    (aspect : IsPow2 (R : ℚ)) (cutoff : IsPow2 X) (Xone : 1 ≤ X)
    (hX : 4096 * (finrank ℚ F : ℝ) * m ≤ (X : ℝ)) (hA : 1 ≤ A)
    (hLam : 0 < lam) (hI : 0 < I) (hρ : 0 < ρ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ lam I
      (fun t => θ.equivFun.symm (χ (e.symm t))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    {a : ℝ}
    (level : (2*j : ℕ) * a ≤ Real.log ((lam : ℝ)/2)/2)
    (hc : 0 < lam/I^2) (hc₁ : lam/I^2 ≤ 1) (coef : lam/I^2 ≤ 2/9*(1/(R : ℚ)))
    (norm : (R : ℚ)*ρ^2+(5/4*I)^2/R ≤ b)
    (axisBudget : let d := finrank ℚ F*m^2
      ((128*d*finrank ℚ F : ℕ) : ℝ) * ((Θ*lam : ℚ) : ℝ) / ((3/4 : ℝ) * I)^2 +
        (primePowerShearVariance d (finrank ℚ F) : ℝ)*((lam/I^2 : ℚ) : ℝ)/2 ≤
        1/(finrank ℚ F*((R : ℚ) : ℝ)^2))
    (tailBudget : let C := calculus U hg j
      Real.log (80 * (finrank ℚ F : ℝ) * C.nZ) *
        (128 * ((finrank ℚ F*m^2 : ℕ) : ℝ) * (finrank ℚ F : ℝ)^2 * ((Θ*lam : ℚ) : ℝ)) ≤
        ((ρ : ℝ)/2^C.t)^2)
    (laws : Laws (writtenPlaneSig n)) {ε : ℝ}
    (child : ∀ S : WrittenImprovementSample n r,
      let w : WrittenShearQuery n := (R,S.2.2,X)
      let plane := decodeShear θ w ⟨aspect,cutoff,Xone⟩
      (¬ ∃ Y, plane.IsLine Y) → ∀ μ ∈ laws w,
        μ.prob {answer | ¬ answer.elim (fun H => plane.IsForm A (H.map θ.equivFun.symm))
          (fun _ => False)} ≤ ε)
    (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let C := calculus U hg j
    let run := independentAscentTrial m R X A (Θ*lam) b T one Z (rationalTableauFlagLift e f)
      (ρ • tableWrittenWeylMetric T one x.2 (j • Shape.ω δ g) f) q G χ
    run.Sure ans (fun out => ∀ form ∈ out,
      C.L.IsMajorized ⟨decodeTableauForm θ e form.1, decodeTableauForm θ e form.2.1, form.2.2⟩) ∧
    ((∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ a) →
      run.prob (gauss.add laws) (· = none) ≤ 1/4 + .ofReal ε) := by
  classical
  intro C run
  let M := reindexNLat C.L e
  let valid := valid_calculus U hg j hj
  let χ₀ := fun t => θ.equivFun.symm (χ (e.symm t))
  let q₀ := decodeTableauForm θ e q
  let G₀ := decodeTableauForm θ e G
  let K₀ := q₀ + ((lam/I^2 : ℚ) : F) • sqf χ₀
  let d := finrank ℚ F*m^2
  let P := primePowerShearBase d G₀
  let cap := ρ • tableWrittenWeylMetric T one x.2 (j • Shape.ω δ g) f
  let χ₁ := fun i => θ.equivFun.symm (χ i)
  let q₁ := q.map θ.equivFun.symm
  let G₁ := G.map θ.equivFun.symm
  let K₁ := q₁ + ((lam/I^2 : ℚ) : F) • sqf χ₁
  let P₁ := primePowerShearBase (n*m^2) G₁
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have deq : n*m^2 = d := congrArg (·*m^2) dim.symm
  have hd : 0 < d := Nat.mul_pos finrank_pos (pow_pos (NeZero.pos m) 2)
  obtain ⟨gPos,nz,pos,trG,tr,width⟩ :=
    independentQuadric_shearConditions valid quadric hI hd axisBudget
  have eqG : G₁ = G₀.submatrix e e := by
    ext i a
    simp [G₁,G₀,decodeTableauForm]
  have eqq : q₁ = q₀.submatrix e e := by
    ext i a
    simp [q₁,q₀,decodeTableauForm]
  have eqχ : χ₁ = χ₀ ∘ e := by
    funext i
    simp [χ₀,χ₁]
  have eqP : P₁ = P.submatrix e e := by
    change primePowerShearBase (n*m^2) G₁ = _
    rw [deq,eqG]
    rfl
  have eqK : K₁ = K₀.submatrix e e := by
    change q₁ + _ = _
    rw [eqq,eqχ]
    rfl
  have gPos₁ : TotPos G₁ := eqG ▸ fun v => (gPos v).submatrix e.injective
  have nz₁ : χ₁ ≠ 0 := by
    rw [eqχ]
    intro hz
    exact nz (e.surjective.injective_comp_right hz)
  have int₁ : M.HasIntegralValues q₁ := eqq ▸ periodReindexIntegral C.L e quadric.integral
  have mem₁ : χ₁ ∈ dualModule M.carrierModule := eqχ ▸ dual_reindex C.L e quadric.functional
  have pos₁ : TotPos K₁ := eqK ▸ fun v => (pos v).submatrix e.injective
  have trG₁ : M.TraceCond (fun v => K₁.map v) G₁ (Θ*lam) := by
    rw [eqK,eqG]
    refine ⟨fun v => (trG.pos v).submatrix e.injective, trG.s_pos, ?_, ?_⟩
    · intro v
      rw [periodReindexTrace]
      exact trG.trace_le v
    · intro v
      apply supForm_le (by exact_mod_cast trG.s_pos.le)
      rintro _ ⟨w, hw, rfl⟩
      change hermitianProduct ((G₀.map v).submatrix e e) (w ∘ e) ≤ _
      exact (hermitianProduct_submatrix (G₀.map v) w e).trans_le (trG.herm_le hw)
  have supχ (v : Place F) : supFun (M.P v) (atPlace v χ₁) ≤ 5/4*I := by
    change supFun ((fun z => z ∘ e) '' C.L.P v) (atPlace v χ₁) ≤ _
    have read : atPlace v χ₁ = (atPlace v χ₀) ∘ e := by rw [eqχ]; rfl
    rw [read]
    apply supFun_le ((supFun_nonneg ..).trans (quadric.sup_le v))
    rintro _ ⟨z,hz,rfl⟩
    have eval : complexValue ((atPlace v χ₀) ∘ e) (z ∘ e) = complexValue (atPlace v χ₀) z :=
      e.sum_comp (fun i => ((atPlace v χ₀) i : ℂ) * z i)
    rw [eval]
    exact (le_supFun (C.L.compact v) (atPlace v χ₀) hz).trans (quadric.sup_le v)
  constructor
  · intro out hOut form hf
    have sound := independentAscentTrial_sound (m := m) hT one hOne B hB short M Z he
      (rationalTableauFlagLift e f) cap q G χ (zero_lt_one.trans hR) ⟨aspect,cutoff,Xone⟩
      hA hρ (mul_pos (by norm_num : (0 : ℚ) < 5/4) hI) hc.le coef norm ans
      gPos₁ nz₁ int₁ pos₁ trG₁ mem₁ (fun v => by change supFun (M.P v) (atPlace v χ₁) ≤ _; push_cast; exact supχ v)
      (fun _ pass => ascentTransverseAccept_spec hT one hOne x U hx v₀ hg hj e f ρ _ pass)
    let Q : MForm F _ := ⟨decodeTableauForm θ e form.1, decodeTableauForm θ e form.2.1, form.2.2⟩
    apply reindexNLat_isMajorized_reflect C.L e Q
    have heq : reindexMForm Q e = ⟨form.1.map θ.equivFun.symm, form.2.1.map θ.equivFun.symm, form.2.2⟩ := by
      have h (q : WrittenCovariance (n := n) (r := r)) :
          (decodeTableauForm θ e q).submatrix e e = q.map θ.equivFun.symm := by
        ext i a
        simp [decodeTableauForm]
      change MForm.mk _ _ _ = _
      rw [h,h]
    exact heq.symm ▸ sound _ hOut form hf
  · intro promise
    have noLine₀ : ∀ W : C.L.Saturated, moduleRank W.1 = 1 →
        (Metric.ofE K₀ pos).degree W.1 ≤ 0 :=
      independentQuadric_noLine valid quadric hI hLam gOne promise level
    have noLine₁ : ∀ W : M.Saturated, moduleRank W.1 = 1 → (Metric.ofE K₁ pos₁).degree W.1 ≤ 0 := by
      revert pos₁
      rw [eqK]
      intro pos₁
      exact noLine_reindex C.L e pos noLine₀
    have tr₁ : ∑ v : Place F, (((P₁.map v)⁻¹ * K₁.map v).trace) ≤ 1/(128*((n*m^2 : ℕ) : ℝ)) := by
      rw [eqP,eqK]
      simp_rw [periodReindexTrace]
      rw [deq]
      exact tr
    have width₁ (v : Place F) : axisVal (P₁.map v) (atPlace v χ₁) +
        (primePowerShearVariance (n*m^2) (finrank ℚ F) : ℝ)*((lam/I^2 : ℚ) : ℝ)/2 ≤
        1/(finrank ℚ F*(R : ℝ)^2) := by
      rw [eqP,eqχ]
      change axisVal ((P.map v).submatrix e e) (atPlace v χ₀ ∘ e) + _ ≤ _
      rw [periodAxisVal_reindex,deq]
      push_cast at *
      exact width v
    let extra (S : WrittenImprovementSample n r) :=
      ¬ periodRoundingAccept T (rationalTableauFlagLift e f) cap 0 S.2.1
    have rare := ascentTransverseIdeal_reject root hT one hOne B hB short x U hx v₀ hg hj e f
      Z he q G χ (zero_lt_one.trans hR) hI hρ quadric axisBudget hc.le hc₁ tailBudget
    have draw := independentShearDraw_joint (M := M.toHermitianLattice) root hT one hOne B hB short Z he q G χ hR
      aspect cutoff Xone hX hc hc₁ gPos₁ nz₁ int₁ mem₁ pos₁ noLine₁ tr₁ width₁ extra (1/16) rare
    have bound : ENNReal.ofReal ((1 : ℝ)/16+3/16) = (1/4 : ℝ≥0∞) := by
      rw [show (1 : ℝ)/16+3/16 = 1/4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
      norm_num
    rw [bound] at draw
    exact independentAscentTrial_failure m R hT one hOne B hB Z (rationalTableauFlagLift e f) cap
      q G χ X A (Θ*lam) b aspect cutoff Xone laws (1/4) ε draw child

end SubexponentialFiltration
