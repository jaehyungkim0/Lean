import PrimeFiltration.SmoothTotientQuadric

namespace PrimeFiltration
open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField OneField
open scoped MatrixOrder

variable {n r u δ g j : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

noncomputable def smoothQuadricFormData
    (Θ : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (m : ℚ) (χ : Fin r → Fin n → ℚ) :
    let M := WrittenCovariance (n := n) (r := r)
    M × M :=
  let B := tableWrittenWeylMetric T one x.2 (j • ω δ g) f
  writtenQuadricForms T B e f (periodQuadricCenterScale Θ m) χ

noncomputable def smoothQuadricLow [Part3.Apps] [Pow2Rule]
    (p Θ : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (m : ℚ) (pieces : WrittenTableauMajorants n s) (scales : AlphaEven hg (2*j) → ℚ)
    (χ : Fin r → Fin n → ℚ) : Alg SamplingAndCoins (Option (WrittenTableauFunctionals n s)) :=
  let forms := smoothQuadricFormData Θ T one x e f m χ
  let lam := periodQuadricLevel Θ m
  smoothTableauRoundingLoop p T one x e part (writtenQuadricLowSet hg j)
    (lam • (forms.1 - forms.2)) pieces (writtenQuadricTolerances (n*p) n hg j scales)

noncomputable def smoothQuadricPreparedData
    (Θ : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (m : ℚ) (χ : Fin r → Fin n → ℚ) (η : WrittenTableauFunctionals n s) :
    let M := WrittenCovariance (n := n) (r := r)
    M × M × M :=
  let forms := smoothQuadricFormData Θ T one x e f m χ
  writtenQuadricLowData e part (periodQuadricLevel Θ m) forms.1 forms.2 η

variable {p D Θ : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ E}
  {T : Fin n → Fin n → Fin n → ℚ}
  [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1500000 in
/-- Every accepted preparation of the written quadric supplies the
covariance sandwich required by the feasibility proof of the high stage. -/
theorem smoothQuadricPreparedData_between (hz : IsPrimitiveRoot ζ p)
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ i, (B₀ i : E) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hj : 2 ≤ j) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (a₀ G : WrittenCovariance (n := n) (r := r))
    (m₀ : MForm E (SST ((2*j) • ω δ g))) (pieces : WrittenTableauMajorants n s)
    (major : (a : AlphaEven hg (2*j)) → MForm E (SST a.1.nu))
    (hΘ : 0 < Θ)
    (good₀ : (calculus U hg j).L.IsMajorized m₀)
    (good : ∀ a, a ≠ ⊥ → ((calculus U hg j).fil.L a).IsMajorized (major a))
    (h₀ : a₀.map θ.equivFun.symm = m₀.φ.submatrix e e)
    (hG : G.map θ.equivFun.symm = m₀.G.submatrix e e)
    (hp₀ : ∀ a, a ≠ ⊥ → (pieces a).1.map θ.equivFun.symm = (major a).φ.submatrix (part a) (part a))
    (hpG : ∀ a, a ≠ ⊥ → (pieces a).2.map θ.equivFun.symm = (major a).G.submatrix (part a) (part a))
    (topDim : r*n ≤ D)
    (subDim : ∀ a, a ≠ ⊥ → s a * n ≤ D)
    (weighted : ∑ a with a ≠ ⊥, ((calculus U hg j).w a : ℝ) * Real.sqrt (major a).s ≤ periodQuadricMass Θ m₀.s)
    (refBudget : let C := calculus U hg j
      4 * latticeRoundingTheta (n*p) (finrank ℚ E) C.nZ * (2 : ℝ)^C.t ≤ Θ)
    (shapeBudget : let C := calculus U hg j
      32 * periodQuadricErrorFactor (n*p) (finrank ℚ E) C.nZ ≤ Θ)
    (answers : AllowedAnswers SamplingAndCoins)
    (χ : Fin r → Fin n → ℚ) (η : WrittenTableauFunctionals n s) :
    let I := periodQuadricCenterScale Θ m₀.s
    let lam := periodQuadricLevel Θ m₀.s
    let first := Alg.tries 3 (smoothQuadricFlagFunctional p T one x e f I a₀ G)
    let low := smoothQuadricLow p Θ T one x e f part m₀.s pieces (fun a => (major a).s) χ
    let d := smoothQuadricPreparedData Θ T one x e f part m₀.s χ η
    first.Out answers (some χ) → low.Out answers (some η) →
      ∀ v : Place E, let T := (calculus U hg j).L.T.map v
      let B := (decodeTableauForm θ e d.2.2).map v
      ((lam : ℝ)/2) • T ≤ B ∧ B ≤ (2*(lam : ℝ)) • T := by
  intro I lam first low d firstOut lowOut
  let C := calculus U hg j
  let valid := valid_calculus U hg j hj
  let μ := periodQuadricMass Θ m₀.s
  let ρ := writtenQuadricTolerances (n*p) n hg j (fun a => (major a).s)
  let B := tableWrittenWeylMetric T one x.2 (j • ω δ g) f
  let χ₀ := fun t => θ.equivFun.symm (χ (e.symm t))
  let forms := writtenQuadricForms T B e f I χ
  let X := periodQuadricVanishing C I lam χ₀
  let Y := lam • (forms.1 - forms.2)
  let lowSet := writtenQuadricLowSet hg j
  have metric : B.map θ.equivFun.symm = C.L'.T.submatrix f f := by
    have h := tableWrittenWeylMetric_eq hT one hOne x.2 (j • ω δ g) f
    rw [primePowerLatDataMetric_eq x U hx v₀] at h
    exact h
  obtain ⟨μPos, lamPos, IPos, lamLo, _, ILo⟩ := periodQuadricScales_spec hΘ good₀.s_pos
  have μR : (0 : ℝ) < μ := Rat.cast_pos.2 μPos
  have boundχ : latticeRoundingTheta (n*p) (finrank ℚ E) C.nZ * Real.sqrt m₀.s * 2^C.t ≤ (I/4 : ℚ) := by
    have h := mul_le_mul_of_nonneg_right refBudget (Real.sqrt_nonneg (m₀.s : ℝ))
    have place : latticeRoundingTheta (n*p) (finrank ℚ E) C.nZ * Real.sqrt m₀.s * 2^C.t * 4 ≤ I := by
      calc
        _ = (4 * latticeRoundingTheta (n*p) (finrank ℚ E) C.nZ * (2 : ℝ)^C.t) * Real.sqrt m₀.s := by ring
        _ ≤ _ := h.trans ILo
    push_cast
    linarith
  have costBudget : 32 * periodQuadricErrorFactor (n*p) (finrank ℚ E) C.nZ * (μ : ℝ) ≤ lam :=
    (mul_le_mul_of_nonneg_right shapeBudget μR.le).trans lamLo
  have ρEq : ρ = periodQuadricTolerance C (n*p) (fun a => (major a).s) :=
    writtenQuadricTolerances_eq θ U hg _
  have budgets := periodQuadricTolerance_spec valid μR (fun a ha => (good a ha).s_pos) weighted costBudget
  rw [← ρEq] at budgets
  obtain ⟨rhoLower, lowCap, _⟩ := budgets
  have flag := smoothQuadricFlagFunctional_spec hz B₀ hB₀ hT one hOne x U hx v₀ hg hj e f
    I a₀ G m₀ topDim good₀ h₀ hG boundχ answers
  change (Alg.tries 3 (smoothQuadricFlagFunctional p T one x e f I a₀ G)).Out
    answers (some χ) at firstOut
  have rounded := flag.1.sure _ (Alg.out_tries firstOut) χ rfl
  have lowEq : lowSet = periodQuadricLowSet C := writtenQuadricLowSet_eq U hg hj
  have lowNe (a : AlphaEven hg (2*j)) (ha : a ∈ lowSet) : a ≠ ⊥ := by
    rw [lowEq] at ha
    exact (Finset.mem_filter.1 ha).2.1
  have formEq := writtenQuadricForms_eq_of_table hT U hg e f B metric I χ
  have written : Y.map θ.equivFun.symm = X.submatrix e e :=
    writtenQuadricVanishing_eq θ e formEq.1 formEq.2 lam
  dsimp only [low, smoothQuadricLow, smoothQuadricFormData] at lowOut
  change (smoothTableauRoundingLoop p T one x e part lowSet Y pieces ρ).Out answers (some η) at lowOut
  have passed := (smoothTableauRoundingLoop_spec hz B₀ hB₀ hT one hOne x U hx v₀ hj e part lowSet
    Y X written pieces ρ major (fun a ha => subDim a (lowNe a ha)) (fun a ha => good a (lowNe a ha))
    (fun a ha => hp₀ a (lowNe a ha)) (fun a ha => hpG a (lowNe a ha)) (fun a ha => rhoLower a (lowNe a ha))
    answers).1.sure _ lowOut η rfl
  rw [lowEq] at passed
  obtain ⟨_, _, _, _, bounds⟩ := periodQuadricLowInput_correct valid IPos lamPos rounded passed lowCap
  have eq := (writtenQuadricLowData_eq θ U hj e part lam I χ₀ forms.1 forms.2 η formEq.1 formEq.2).2.2
  intro v
  dsimp only [d, smoothQuadricPreparedData, smoothQuadricFormData]
  change _ ≤ (decodeTableauForm θ e (writtenQuadricLowData e part lam forms.1 forms.2 η).2.2).map v ∧
    (decodeTableauForm θ e (writtenQuadricLowData e part lam forms.1 forms.2 η).2.2).map v ≤ _
  rw [eq]
  exact bounds v

end PrimeFiltration
