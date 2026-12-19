import SubexponentialFiltration.PreparedAscent

namespace SubexponentialFiltration

open QL QL.P01 QL.Square QL.Descent Matrix Module NumberField PrimeFiltration OneField
open scoped MatrixOrder

set_option maxHeartbeats 2300000 in
theorem preparedAscent_asks {m n r u δ g j D : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (root : IsPrimitiveRoot ζ m) (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • Shape.ω δ g)) (f : Fin u ≃ SST (j • Shape.ω δ g))
    (Z : Fin D → Fin r → Fin n → ℚ)
    (he : IsZBasis (sharpMod (reindexNLat (calculus U hg j).L e).carrierModule)
      (fun i a => θ.equivFun.symm (Z i a)))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {R : ℕ} (hR : 1 < R) {X A Θ lam I ρ b : ℚ} (hI : 0 < I)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ lam I
      (fun t => θ.equivFun.symm (χ (e.symm t))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (hc : 0 ≤ lam/I^2) (hc₁ : lam/I^2 ≤ 1)
    (axisBudget : let d := finrank ℚ F*m^2
      ((128*d*finrank ℚ F : ℕ) : ℝ) * ((Θ*lam : ℚ) : ℝ) / ((3/4 : ℝ) * I)^2 +
        (primePowerShearVariance d (finrank ℚ F) : ℝ)*((lam/I^2 : ℚ) : ℝ)/2 ≤
        1/(finrank ℚ F*((R : ℚ) : ℝ)^2))
    (ans : AllowedAnswers (WrittenImprovementSig n)) (positive : 1 ≤ D) :
    let run := independentAscentTrial m R X A (Θ*lam) b T one Z (rationalTableauFlagLift e f)
      (ρ • tableWrittenWeylMetric T one x.2 (j • Shape.ω δ g) f) q G χ
    run.Asks ans ((OnInstance D) ⊕ᵥ fun _ => True) := by
  classical
  intro run
  let C := calculus U hg j
  let M := reindexNLat C.L e
  let valid := valid_calculus U hg j hj
  let χ₀ := fun t => θ.equivFun.symm (χ (e.symm t))
  let q₀ := decodeTableauForm θ e q
  let G₀ := decodeTableauForm θ e G
  let K₀ := q₀ + ((lam/I^2 : ℚ) : F) • sqf χ₀
  let d := finrank ℚ F*m^2
  let P := primePowerShearBase d G₀
  let χ₁ := fun i => θ.equivFun.symm (χ i)
  let q₁ := q.map θ.equivFun.symm
  let G₁ := G.map θ.equivFun.symm
  let K₁ := q₁ + ((lam/I^2 : ℚ) : F) • sqf χ₁
  let P₁ := primePowerShearBase (n*m^2) G₁
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have deq : n*m^2 = d := congrArg (·*m^2) dim.symm
  have hd : 0 < d := Nat.mul_pos finrank_pos (pow_pos (NeZero.pos m) 2)
  obtain ⟨gPos,nz,pos,_,tr,width⟩ :=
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
  have trace : ∑ v : Place F, (((P₁.map v)⁻¹ * K₁.map v).trace) ≤ 1/(128*((n*m^2 : ℕ) : ℝ)) := by
    rw [eqP,eqK]
    simp_rw [periodReindexTrace]
    rw [deq]
    exact tr
  let variance := primePowerShearVariance (n*m^2) (finrank ℚ F)
  have vd : (1 : ℝ) ≤ variance := by
    have h : 0 < variance := Nat.mul_pos (Nat.mul_pos (by decide) (deq.symm ▸ hd)) finrank_pos
    exact_mod_cast Nat.succ_le_iff.2 h
  have width₁ (v : Place F) : axisVal (P₁.map v) (atPlace v χ₁) ≤ (variance : ℝ) := by
    have w : axisVal (P₁.map v) (atPlace v χ₁) +
        (variance : ℝ)*((lam/I^2 : ℚ) : ℝ)/2 ≤ 1/(finrank ℚ F*(R : ℝ)^2) := by
      rw [eqP,eqχ]
      change axisVal ((P.map v).submatrix e e) (atPlace v χ₀ ∘ e) + _ ≤ _
      rw [periodAxisVal_reindex]
      dsimp only [variance]
      rw [deq]
      push_cast at *
      exact width v
    have hn : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := F))
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR.le
    have den := one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ (n := 2) hR')
    have c : 0 ≤ ((lam/I^2 : ℚ) : ℝ) := Rat.cast_nonneg.mpr hc
    exact ((le_add_of_nonneg_right (by positivity)).trans w).trans
      (((div_le_one (zero_lt_one.trans_le den)).2 den).trans vd)
  have valid := (independentShearSampler_spec (M := M.toHermitianLattice) root hT one hOne Z he q G χ hc hc₁
    gPos₁ nz₁ int₁ mem₁ pos₁ trace width₁).1
  unfold run independentAscentTrial
  apply Alg.Asks.andThen
  · apply Alg.Asks.bind
    · unfold independentShearDraw
      apply Alg.Asks.inl
      exact .bind (asks_sample ⟨valid,positive,le_rfl⟩) (fun _ _ => .step)
    · exact fun _ _ => .step
  · intro _ _
    exact .step_bind (.bind (.ask trivial) (fun _ _ => .step))

end SubexponentialFiltration
