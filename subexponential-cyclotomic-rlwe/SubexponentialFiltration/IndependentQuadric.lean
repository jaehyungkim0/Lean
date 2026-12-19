import PrimeFiltration.SmoothTotientQuadric

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField PrimeFiltration OneField
open scoped ENNReal MatrixOrder Kronecker

section Program

variable {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
variable {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

/-- The written quadric with independently specified exceptional
functional and vanishing-form scales. Each stage uses the corresponding
checked implementation from the smooth-degree project. -/
noncomputable def independentQuadric (p : ℕ) [NeZero p] {N : ℕ} (D₀ : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (a₀ G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (I lam : ℚ)
    (pieces : WrittenTableauMajorants n s) (scales : AlphaEven hg (2*j) → ℚ) :
    let M := Matrix (Fin r) (Fin r) (Fin n → ℚ)
    Alg SamplingAndCoins (Option ((Fin r → Fin n → ℚ) × M × M)) :=
  let ρ := writtenQuadricTolerances (n*p) n hg j scales
  let B := tableWrittenWeylMetric T one x.2 (j • ω δ g) f
  (Alg.tries 3 (smoothQuadricFlagFunctional p T one x e f I a₀ G)).andThen fun χ =>
    let forms := writtenQuadricForms T B e f I χ
    let low := smoothTableauRoundingLoop p T one x e part (writtenQuadricLowSet hg j)
      (lam • (forms.1 - forms.2)) pieces ρ
    low.andThen fun η =>
      let d := writtenQuadricLowData e part lam forms.1 forms.2 η
      (Alg.tries 3 (smoothTableauLowRank p D₀ T one x e f part lam d.1 d.2.1 d.2.2 pieces ρ)).bind
        fun o => Alg.step [] (o.map fun output => (χ, output))

end Program

variable {p n r u δ g j D Θ : ℕ} {hg : g ∈ Set.Ioo 0 δ}
  {s : AlphaEven hg (2*j) → ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ E}
  {T : Fin n → Fin n → Fin n → ℚ}
  [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 3000000 in
/-- The separated scale budgets suffice for the prepared quadric. The
weighted component estimate controls only `lam`. Sampling the exceptional
functional uses only `I` and the input tensor scale. The compression budget
`Θ` bounds the resulting majorizer on flags. -/
theorem independentQuadric_spec (hz : IsPrimitiveRoot ζ p)
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ i, (B₀ i : E) = θ i)
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((B₀ i : E) : _))
    (short : ∀ (v : Place E) j, |v (B₀ j : E)| ≤ p)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hj : 2 ≤ j) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (a₀ G : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (m₀ : MForm E (SST ((2*j) • ω δ g))) (pieces : WrittenTableauMajorants n s)
    (major : (a : AlphaEven hg (2*j)) → MForm E (SST a.1.nu))
    {I lam : ℚ} (IPos : 0 < I) (lamPos : 0 < lam)
    {μ : ℝ} (muPos : 0 < μ)
    (good₀ : (calculus U hg j).L.IsMajorized m₀)
    (good : ∀ a, a ≠ ⊥ → ((calculus U hg j).fil.L a).IsMajorized (major a))
    (h₀ : a₀.map θ.equivFun.symm = m₀.φ.submatrix e e)
    (hG : G.map θ.equivFun.symm = m₀.G.submatrix e e)
    (hp₀ : ∀ a, a ≠ ⊥ → (pieces a).1.map θ.equivFun.symm = (major a).φ.submatrix (part a) (part a))
    (hpG : ∀ a, a ≠ ⊥ → (pieces a).2.map θ.equivFun.symm = (major a).G.submatrix (part a) (part a))
    (topDim : r*n ≤ D)
    (subDim : ∀ a, a ≠ ⊥ → s a * n ≤ D)
    (weighted : ∑ a with a ≠ ⊥, ((calculus U hg j).w a : ℝ) * Real.sqrt (major a).s ≤ μ)
    (refBudget : let C := calculus U hg j
      latticeRoundingTheta (n*p) (finrank ℚ E) C.nZ * Real.sqrt m₀.s * (2 : ℝ)^C.t ≤ (I/4 : ℚ))
    (shapeBudget : let C := calculus U hg j
      32 * periodQuadricErrorFactor (n*p) (finrank ℚ E) C.nZ * μ ≤ (lam : ℝ))
    (quality : let b := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
      6*tableauRoundCount r (cLow δ)*b^2 + 1 ≤ Θ)
    (answers : AllowedAnswers SamplingAndCoins) :
    let C := calculus U hg j
    let alg := independentQuadric p D₀ T one x e f part a₀ G I lam pieces (fun a => (major a).s)
    alg.Abides answers (OnInstance D) (fun o => ∀ res ∈ o,
      PeriodQuadricResult C Θ lam I
        (fun z => θ.equivFun.symm (res.1 (e.symm z)))
        (decodeTableauForm θ e res.2.1) (decodeTableauForm θ e res.2.2)) ∧
    alg.prob gauss (· = none) ≤ 1/2 := by
  let C := calculus U hg j
  let valid := valid_calculus U hg j hj
  let ρ := writtenQuadricTolerances (n*p) n hg j (fun a => (major a).s)
  let B := tableWrittenWeylMetric T one x.2 (j • ω δ g) f
  let Form := Matrix (Fin r) (Fin r) (Fin n → ℚ)
  let Dχ (χ : Fin r → Fin n → ℚ) t := θ.equivFun.symm (χ (e.symm t))
  let Fχ (χ : Fin r → Fin n → ℚ) := writtenQuadricForms T B e f I χ
  let Vχ (χ : Fin r → Fin n → ℚ) := periodQuadricVanishing C I lam (Dχ χ)
  let lowSet := writtenQuadricLowSet hg j
  let highSet := writtenTableauHighSet hg j
  let Dη (η : WrittenTableauFunctionals n s) a t := θ.equivFun.symm (η a ((part a).symm t))
  let Goodχ χ := C.L.Rounded C.lift₀ C.L'.T (I/4) ((I : E) • C.psi₀) (Dχ χ)
  let Goodη χ η := C.fil.Passed C.L.T (periodQuadricLowSet C) ρ (Vχ χ) (Dη η)
  let Result (b : (Fin r → Fin n → ℚ) × Form × Form) :=
    PeriodQuadricResult C Θ lam I (Dχ b.1) (decodeTableauForm θ e b.2.1) (decodeTableauForm θ e b.2.2)
  let first := Alg.tries 3 (smoothQuadricFlagFunctional p T one x e f I a₀ G)
  let low χ := smoothTableauRoundingLoop p T one x e part lowSet
    (lam • ((Fχ χ).1 - (Fχ χ).2)) pieces ρ
  let high χ η :=
    let d := writtenQuadricLowData e part lam (Fχ χ).1 (Fχ χ).2 η
    smoothTableauLowRank p D₀ T one x e f part lam d.1 d.2.1 d.2.2 pieces ρ
  let finish χ η := (Alg.tries 3 (high χ η)).bind fun o => Alg.step [] (o.map fun result => (χ, result))
  have card_eq : Fintype.card (SST ((2*j) • ω δ g)) = r := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr e).symm
  have npos : 0 < n := by
    rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]
    exact finrank_pos
  have metric : B.map θ.equivFun.symm = C.L'.T.submatrix f f := by
    have h := tableWrittenWeylMetric_eq hT one hOne x.2 (j • ω δ g) f
    rw [primePowerLatDataMetric_eq x U hx v₀] at h
    exact h
  have nb : 0 < C.nZ := Nat.succ_le_iff.1 valid.one_le_nZ
  have ρEq : ρ = periodQuadricTolerance C (n*p) (fun a => (major a).s) :=
    writtenQuadricTolerances_eq θ U hg _
  have budgets := periodQuadricTolerance_spec valid muPos
    (fun a ha => (good a ha).s_pos) weighted shapeBudget
  rw [← ρEq] at budgets
  obtain ⟨rhoLower,lowCap,highCap⟩ := budgets
  have hWide : 0 < n*p := Nat.mul_pos npos (NeZero.pos p)
  have oneLe := latticeRoundingTheta_one_le hWide
    (Module.finrank_pos (R := ℚ) (M := E)) nb
  have rhoPlain (a : AlphaEven hg (2*j)) (ha : a ≠ ⊥) :
      (C.eps a : ℝ) * Real.sqrt (major a).s ≤ ρ a := by
    have h := rhoLower a ha
    rw [valid.eps_eq] at h
    calc
      _ = 1 * Real.sqrt (major a).s * (C.eps a : ℝ) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right oneLe
        (Real.sqrt_nonneg (major a).s)) (Rat.cast_nonneg.2 (valid.eps_pos a).le)).trans h
  have lowEq : lowSet = periodQuadricLowSet C := writtenQuadricLowSet_eq U hg hj
  have highEq : highSet = periodQuadricHighSet C := rfl
  have lowNe (a : AlphaEven hg (2*j)) (ha : a ∈ lowSet) : a ≠ ⊥ := by
    rw [lowEq] at ha
    exact (Finset.mem_filter.1 ha).2.1
  have highNe (a : AlphaEven hg (2*j)) (ha : a ∈ highSet) : a ≠ ⊥ := by
    intro eq
    have hh := (Finset.mem_filter.1 ha).2
    have sz := (valid.size_lt_two a).2 eq
    change a.1.size < 2 at sz
    unfold eStar at hh
    omega
  have firstSpec (ans : AllowedAnswers SamplingAndCoins) :
      first.Abides ans (OnInstance D) (fun o => ∀ χ ∈ o, Goodχ χ) ∧
      first.prob gauss (· = none) ≤ (1/2)^3 := by
    have h := smoothQuadricFlagFunctional_spec hz B₀ hB₀ hT one hOne x U hx v₀ hg hj e f
      I a₀ G m₀ topDim good₀ h₀ hG refBudget ans
    exact ⟨h.1.tries, Alg.prob_tries h.2⟩
  have lowSpec (χ : Fin r → Fin n → ℚ) (ans : AllowedAnswers SamplingAndCoins) :
      (low χ).Abides ans (OnInstance D) (fun o => ∀ η ∈ o, Goodη χ η) ∧
      (low χ).prob gauss (· = none) ≤ 1/4 := by
    have forms := writtenQuadricForms_eq_of_table hT U hg e f B metric I χ
    have eq := writtenQuadricVanishing_eq θ e forms.1 forms.2 lam
    have h := smoothTableauRoundingLoop_spec hz B₀ hB₀ hT one hOne x U hx v₀ hj e part lowSet
      _ (Vχ χ) eq pieces ρ major (fun a ha => subDim a (lowNe a ha)) (fun a ha => good a (lowNe a ha))
      (fun a ha => hp₀ a (lowNe a ha)) (fun a ha => hpG a (lowNe a ha)) (fun a ha => rhoLower a (lowNe a ha)) ans
    exact ⟨⟨h.1.sure.mono (by intro o ho η hm; dsimp only [Goodη]; rw [← lowEq]; exact ho η hm),h.1.asks⟩, h.2⟩
  have finishSpec (χ : Fin r → Fin n → ℚ) (η : WrittenTableauFunctionals n s) (hχ : Goodχ χ) (hη : Goodη χ η)
      (ans : AllowedAnswers SamplingAndCoins) :
      (finish χ η).Abides ans (OnInstance D) (fun o => ∀ res ∈ o, Result res) ∧
      (finish χ η).prob gauss (· = none) ≤ (1/2)^3 := by
    let d := writtenQuadricLowData e part lam (Fχ χ).1 (Fχ χ).2 η
    have forms := writtenQuadricForms_eq_of_table hT U hg e f B metric I χ
    obtain ⟨eqF,eqΨ,eqK⟩ := writtenQuadricLowData_eq θ U hj e part lam I (Dχ χ)
      (Fχ χ).1 (Fχ χ).2 η forms.1 forms.2
    obtain ⟨int, _, symm, inHigh, bounds⟩ := periodQuadricLowInput_correct valid IPos lamPos hχ hη lowCap
    have subDimN : n ≤ D := by
      have hr : 0 < r := (e.symm (ssTop _)).pos
      exact (Nat.le_mul_of_pos_left _ hr).trans topDim
    have h := smoothTableauLowRank_spec hz B₀ hB₀ D₀ cols short hT one hOne x U hx v₀ hj
      e f part lam lamPos d.1 d.2.1 d.2.2 (eqK.symm ▸ symm)
      (fun v => eqK.symm ▸ (bounds v).1) (fun v => eqK.symm ▸ (bounds v).2)
      (eqF.symm ▸ int) (eqK.symm ▸ eqΨ.symm ▸ eqF.symm ▸ inHigh) quality pieces ρ major subDimN
      (fun a ha => subDim a (highNe a ha)) (fun a ha => good a (highNe a ha))
      (fun a ha => hp₀ a (highNe a ha)) (fun a ha => hpG a (highNe a ha)) (fun a ha => rhoLower a (highNe a ha))
      (by
        change 2 * ∑ a ∈ highSet, (ρ a : ℝ) ≤ tableauShift lam r
        rw [highEq, ← card_eq]
        exact highCap) ans
    have certified := h.1.tries (N := 3)
    refine ⟨certified.bind ?_, ?_⟩
    · intro o ok
      refine ⟨Alg.Sure.step ?_, Alg.Asks.step⟩
      intro res hres
      cases o with
      | none => contradiction
      | some z =>
        have pairEq : some (χ, z) = some res := hres
        obtain rfl : (χ, z) = res := Option.some.inj pairEq
        obtain ⟨fint,chg,lower,tr⟩ := ok z rfl
        rw [eqF] at chg
        rw [eqΨ, ← congrArg (tableauShift lam) card_eq] at lower
        rw [eqΨ] at tr
        exact periodQuadricResult_of_rounding valid IPos lamPos hχ hη good rhoPlain lowCap highCap fint chg lower tr
    · change ((Alg.tries 3 (high χ η)).bind fun o => Alg.step [] (o.map fun out => (χ, out))).prob gauss
        (· = none) ≤ _
      rw [Alg.prob_bind_step]
      have eq : (fun o : Option (Form × Form) => o.map (fun out => (χ, out)) = none) = (· = none) := by
        funext o
        cases o <;> simp
      rw [eq]
      exact Alg.prob_tries h.2
  have ok := (firstSpec answers).1.andThen (fun χ hχ =>
    (lowSpec χ answers).1.andThen (fun η hη => (finishSpec χ η hχ hη answers).1))
  have fail := Alg.prob_andThen (firstSpec gauss.ans).2 fun χ o => by
    have hχ := (firstSpec gauss.ans).1.sure _ o χ rfl
    exact Alg.prob_andThen (lowSpec χ gauss.ans).2 fun η h =>
      (finishSpec χ η hχ ((lowSpec χ gauss.ans).1.sure _ h η rfl) gauss.ans).2
  have half : ((1/2 : ℝ≥0∞)^3 + (1/4 + (1/2)^3)) ≤ 1/2 := by
    have r : ((1/2 : NNReal)^3 + (1/4 + (1/2)^3)) ≤ 1/2 :=
      NNReal.coe_le_coe.1 (by norm_num)
    have e := ENNReal.coe_le_coe.2 r
    push_cast [ENNReal.coe_div (two_ne_zero : (2 : NNReal) ≠ 0),
      ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0)] at e
    exact e
  dsimp only [independentQuadric]
  change (first.andThen fun χ => (low χ).andThen (finish χ)).Abides answers (OnInstance D)
    (fun o => ∀ res ∈ o, Result res) ∧ _
  exact ⟨ok, fail.trans half⟩

end SubexponentialFiltration
