import PrimeFiltration.SmoothTotientTableauLoop
import PrimeFiltration.SmoothTotientTableauTerminal
import PrimeFiltration.PeriodTableauLowRankSpec

namespace PrimeFiltration

open QL QL.P01 QL.Square QL.Shape QL.Descent Matrix Module NumberField OneField
open scoped ENNReal MatrixOrder

section

variable {n δ g j r u : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

/-- The complete low-rank covariance and terminal rounding attempt in
the oracle model, with its stopping count computed from the shape. -/
noncomputable def smoothTableauLowRankTrial
    (p : ℕ) [NeZero p] {N : ℕ} (D₀ : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (half : Fin u ≃ SST (j • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (lam : ℚ) (F Ψ K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (major : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    let Mat := Matrix (Fin r) (Fin r) (Fin n → ℚ)
    Alg SamplingAndCoins (Option (Mat × Mat)) :=
  let H := tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e
  let K₁ := writtenTableauShiftedForm lam H K
  let batch := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
  let R := tableauRoundCount r (cLow δ)
  (smoothTableauHistoryLoop p (3*lam) D₀ T one x hg e half K₁ R).andThen
    fun hist => smoothTableauTerminalAlg p batch T one x e f (tableauShift lam r) F Ψ K₁ hist major ρ

/-- A bounded amplification of the complete low-rank attempt. -/
noncomputable def smoothTableauLowRank
    (p : ℕ) [NeZero p] {N : ℕ} (D₀ : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (half : Fin u ≃ SST (j • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (lam : ℚ) (F Ψ K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (major : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    let Mat := Matrix (Fin r) (Fin r) (Fin n → ℚ)
    Alg SamplingAndCoins (Option (Mat × Mat)) :=
  Alg.tries 3 (smoothTableauLowRankTrial p D₀ T one x e half f lam F Ψ K major ρ)

end

variable {p n δ g j r u D Θ : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}
    [NeZero p] {K₀ : Type} [Field K₀] [NumberField K₀]
    [IsCyclotomicExtension {p} ℚ K₀] {ζ : K₀} {E : IntermediateField ℚ K₀}
    {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [IsTotallyReal E]

set_option maxHeartbeats 2700000 in
/-- Both stages of the written low-rank routine are connected by the actual
history and the computed stopping parameters. Bounded amplification gives
failure at most one half. -/
theorem smoothTableauLowRank_spec (hz : IsPrimitiveRoot ζ p)
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ i, (B₀ i : E) = θ i)
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((B₀ i : E) : _))
    (short : ∀ (v : Place E) j, |v (B₀ j : E)| ≤ p)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hj : 2 ≤ j) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (half : Fin u ≃ SST (j • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (lam : ℚ) (hlam : 0 < lam) (F Ψ K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (Ksym : (decodeTableauForm θ e K).IsSymm)
    (klo : ∀ v : Place E, ((lam : ℝ)/2) • (calculus U hg j).L.T.map v ≤ (decodeTableauForm θ e K).map v)
    (khi : ∀ v : Place E, (decodeTableauForm θ e K).map v ≤ (2*(lam : ℝ)) • (calculus U hg j).L.T.map v)
    (integral : (calculus U hg j).L.HasIntegralValues (decodeTableauForm θ e F))
    (inHigh : decodeTableauForm θ e K - decodeTableauForm θ e Ψ - decodeTableauForm θ e F ∈ (calculus U hg j).high)
    (quality : let b := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
      6*tableauRoundCount r (cLow δ)*b^2 + 1 ≤ Θ)
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ)
    (major : (a : AlphaEven hg (2*j)) → MForm E (SST a.1.nu))
    (hnD : n ≤ D)
    (bound : ∀ a ∈ writtenTableauHighSet hg j, (s a)*n ≤ D)
    (good : ∀ a ∈ writtenTableauHighSet hg j, ((calculus U hg j).fil.L a).IsMajorized (major a))
    (a₀ : ∀ a ∈ writtenTableauHighSet hg j, (G a).1.map θ.equivFun.symm = (major a).φ.submatrix (f a) (f a))
    (aG : ∀ a ∈ writtenTableauHighSet hg j, (G a).2.map θ.equivFun.symm = (major a).G.submatrix (f a) (f a))
    (hρ : ∀ a ∈ writtenTableauHighSet hg j, latticeRoundingTheta (n*p) (finrank ℚ E) (calculus U hg j).nZ *
      Real.sqrt (major a).s * (calculus U hg j).fil.ε a ≤ ρ a)
    (roundCap : (2 * ∑ a ∈ writtenTableauHighSet hg j, (ρ a : ℝ)) ≤ tableauShift lam r)
    (answers : AllowedAnswers SamplingAndCoins) :
    let C := calculus U hg j
    let alg := smoothTableauLowRank p D₀ T one x e half f lam F Ψ K G ρ
    alg.Abides answers (OnInstance D) (fun o => ∀ res ∈ o,
      let F' := decodeTableauForm θ e res.1
      let Q := decodeTableauForm θ e res.2
      let K' := F' + decodeTableauForm θ e Ψ
      C.L.HasIntegralValues F' ∧ F' - decodeTableauForm θ e F ∈ C.high ∧
        TotLe ((tableauShift lam r : E) • C.L.T) K' ∧
        C.L.TraceCond (fun v => K'.map v) Q ((Θ : ℚ)*lam)) ∧ alg.prob gauss (· = none) ≤ 1/2 := by
  let C := calculus U hg j
  let H := tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e
  let K₁ := writtenTableauShiftedForm lam H K
  let rds := tableauRoundCount r (cLow δ)
  let σ := tableauShift lam r
  let b := 3*lam
  let batch := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
  let low := smoothTableauHistoryLoop p b D₀ T one x hg e half K₁ rds
  let high := fun hist => smoothTableauTerminalAlg p batch T one x e f σ F Ψ K₁ hist G ρ
  let V := decodeTableauForm θ e K₁
  let S := (Θ : ℚ)*lam
  let Good (hist : WrittenCovarianceHistory n r) :=
    hist.length = rds ∧ TableauSumInv C batch b V
      (fun l => decodeTableauForm θ e (hist.getD l 0)) rds
  let Result (res : WrittenCovariance (n := n) (r := r) × WrittenCovariance (n := n) (r := r)) :=
    let F' := decodeTableauForm θ e res.1
    let Q := decodeTableauForm θ e res.2
    let K' := F' + decodeTableauForm θ e Ψ
    C.L.HasIntegralValues F' ∧ F' - decodeTableauForm θ e F ∈ C.high ∧
      TotLe ((σ : E) • C.L.T) K' ∧ C.L.TraceCond (fun v => K'.map v) Q S
  have hr : 0 < r := (e.symm (ssTop _)).pos
  have hb : 0 < b := by dsimp [b]; positivity
  have hσ : 0 < σ := tableauShift_pos hlam hr
  have hΘ : 0 < Θ := by dsimp only at quality; omega
  have hS : 0 < S := by dsimp [S]; positivity
  have metric : H.map θ.equivFun.symm = C.L.T.submatrix e e := by
    have m := tableWrittenWeylMetric_eq hT one hOne x.2 ((2*j) • ω δ g) e
    rw [primePowerLatDataMetric_eq x U hx v₀] at m
    exact m
  have memory := writtenTableauShiftedForm_eq θ e lam H K metric
  have bounds (v : Place E) :=
    writtenTableauShiftedForm_between θ e lam hlam hr H K metric C.L.totPos v (klo v) (khi v)
  have symm : V.IsSymm := by
    change (decodeTableauForm θ e (writtenTableauShiftedForm lam H K)).IsSymm
    rw [memory]
    exact Ksym.sub (C.L.totPos.isSymm.smul _)
  have gHigh : V + (3*σ : ℚ) • C.L.T - decodeTableauForm θ e Ψ - decodeTableauForm θ e F ∈ C.high := by
    change decodeTableauForm θ e (writtenTableauShiftedForm lam H K) + _ - _ - _ ∈ C.high
    rw [memory, sub_add_cancel]
    exact inHigh
  have initial (v : Place E) :
      NormLe (C.L.T.map v) ((C.proj V).map v) ((cLow δ : ℝ) * (2*(lam : ℝ))) := by
    have lower : 0 ≤ V.map v :=
      (smul_nonneg (by positivity : 0 ≤ (b : ℝ)/12) (C.L.totPos v).posSemidef.nonneg).trans (bounds v).1
    have upper : V.map v ≤ (2*(lam : ℝ)) • C.L.T.map v := by
      have eq : 2*((3*lam : ℚ) : ℝ)/3 = 2*(lam : ℝ) := by push_cast; ring
      simpa only [eq] using (bounds v).2
    exact tableauInitialProjection_bound C (valid_calculus U hg j hj) V symm v
      (Rat.cast_nonneg.2 hlam.le) lower upper
  have testedLow (ans : AllowedAnswers SamplingAndCoins) :
      low.Abides ans (OnInstance D) (fun o => ∀ hist ∈ o, Good hist) ∧
        low.prob gauss (· = none) ≤ 1/2 := by
    have proof := smoothTableauHistoryLoop_spec hz B₀ hB₀ D₀ cols short hT one hOne x U hx v₀ hg hj e half b hb K₁
      (fun v => (bounds v).1) (fun v => (bounds v).2) rds ans
    exact ⟨⟨proof.1.sure, proof.1.asks.mono (OnInstance.mono hnD)⟩,proof.2⟩
  have testedHigh (hist : WrittenCovarianceHistory n r) (h : Good hist) (ans : AllowedAnswers SamplingAndCoins) :
      (high hist).Abides ans (OnInstance D) (fun o => ∀ res ∈ o, Result res) ∧
        (high hist).prob gauss (· = none) ≤ 1/4 := by
    obtain ⟨len, inv⟩ := h
    have hbatch : 0 < batch := (sketchBatchSize_spec n (3*nZ δ (2*j)) (tg δ g) (cLow δ) (Rat.cast_pos.2 hb)).1
    have positive : 0 < hist.length*batch := by
      rw [len]
      exact Nat.mul_pos (tableauRoundCount_pos r (cLow δ)) hbatch
    have small : ((2:ℝ)^hist.length)⁻¹ * ((cLow δ : ℝ)*(2*(lam : ℝ)) + (b:ℝ)/2^5) ≤ σ := by
      rw [len]
      exact tableauRoundCount_spec hlam hr
    have traceBudget : 2 * ((hist.length*batch : ℕ) : ℝ) * ((batch : ℝ)*b) +
        (2*r : ℝ) * (5*σ) ≤ S := by
      rw [len]
      simpa only [Rat.cast_mul, Rat.cast_natCast, b, S, σ, rds] using tableauRound_trace_budget lam hlam r (cLow δ) batch Θ hr quality
    exact smoothTableauTerminalAlg_spec hz B₀ hB₀ hT one hOne x U hx v₀ hj e f F Ψ K₁ hist
      (by simpa only [len] using inv) hb.le hσ hS positive symm integral gHigh initial small traceBudget
      G ρ major bound good a₀ aG hρ roundCap ans
  have main : (low.andThen high).Abides answers (OnInstance D) (fun o => ∀ res ∈ o, Result res) :=
    (testedLow answers).1.andThen (fun h eligible => (testedHigh h eligible answers).1)
  have prob := Alg.prob_andThen (testedLow gauss.ans).2 fun h o =>
    (testedHigh h ((testedLow gauss.ans).1.sure _ o h rfl) gauss.ans).2
  have amplified := Alg.prob_tries (N := 3) prob
  dsimp only [smoothTableauLowRank, smoothTableauLowRankTrial]
  have bound : ((1/2 + 1/4 : NNReal)^3) ≤ 1/2 :=
    NNReal.coe_le_coe.1 (by norm_num)
  have cast := ENNReal.coe_le_coe.2 bound
  push_cast [ENNReal.coe_div (two_ne_zero : (2 : NNReal) ≠ 0),
    ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0)] at cast
  exact ⟨main.tries, amplified.trans cast⟩

end PrimeFiltration
