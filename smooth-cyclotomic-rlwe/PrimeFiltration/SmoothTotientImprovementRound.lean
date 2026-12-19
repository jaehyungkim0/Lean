import PrimeFiltration.SmoothTotientQuadric
import PrimeFiltration.SmoothTotientImprovementCalls
import PrimeFiltration.PeriodImprovementAttempts
import PrimeFiltration.PeriodImprovementBudget

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField OneField
open scoped ENNReal

/-- A full written improvement round builds its quadric first and then
runs the bounded search from the written Weyl lattice. -/
noncomputable def smoothImprovementRound {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    {hg : g ∈ Set.Ioo 0 δ} {w : AlphaEven hg (2*j) → ℕ}
    (p Θ : ℕ) [NeZero p] {N : ℕ} (D₀ : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (w a) ≃ SST a.1.nu)
    (a₀ s : ℚ) (φ G : WrittenCovariance (n := n) (r := r))
    (pieces : WrittenTableauMajorants n w) (scales : AlphaEven hg (2*j) → ℚ) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementOutput n r δ)) :=
  (Alg.tries 3 (smoothQuadric p Θ D₀ T one x e f part φ G s pieces scales)).inl.andThen fun res =>
    smoothImprovementComplete hg (periodImprovementAttempts r n) p Θ T one x e f a₀ s
      res.2.1 res.2.2 res.1

variable {p n r u δ g j D Θ : ℕ} {hg : g ∈ Set.Ioo 0 δ}
  {s : AlphaEven hg (2*j) → ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ E}
  {T : Fin n → Fin n → Fin n → ℚ}
  [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 3000000 in
theorem smoothImprovementRound_spec (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (short : ∀ v : Place E, ∑ j, |v (θ j)| ≤ (n*p : ℝ))
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((B i : E) : K))
    (boundBasis : ∀ (v : Place E) j, |v (B j : E)| ≤ p)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hj : 2 ≤ j) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (a₀ G : Matrix (Fin r) (Fin r) (Fin n → ℚ))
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
    (quality : let b := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
      6*tableauRoundCount r (cLow δ)*b^2 + 1 ≤ Θ)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ Θ)
    (dyadic : IsPow2 (Θ : ℚ))
    (countBudget : (131072*n^3*p^2)^2 ≤ Θ)
    (tailBudget : let C := calculus U hg j
      2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*((n*p : ℕ) : ℝ)^2*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ dyadic planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let C := calculus U hg j
    let run := smoothImprovementRound p Θ D₀ T one x e f part planeScale m₀.s a₀ G
      pieces (fun a => (major a).s)
    run.Abides ans (WrittenImprovementCalls (n*p) Θ D) (fun out => ∀ (z : WrittenImprovementOutput n r δ), z ∈ out →
      z.elim
        (fun c => C.L.IsMajorized ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩ ∧
          c.2.2 = m₀.s/(Θ : ℚ)^2)
        (fun Y => ∃ W : U.lat.Saturated, Y.map (periodReadTableau θ (Equiv.refl _)) =
          W.1.restrictScalars ℤ ∧ moduleRank W.1 = g ∧ Real.log (periodQuadricMass Θ m₀.s : ℝ) ≤
            2*((2*j : ℕ) : ℝ)*U.lat.metric.degree W.1)) ∧
    run.prob (gauss.add laws) (· = none) ≤ 1/8+1/8 := by
  classical
  intro C run
  let Q := smoothQuadric p Θ D₀ T one x e f part a₀ G m₀.s pieces (fun a => (major a).s)
  let raw := (Alg.tries 3 Q).inl (S' := writtenPlaneSig n)
  have good (accept : AllowedAnswers SamplingAndCoins) :=
    smoothQuadric_spec hz B hB D₀ cols boundBasis hT one hOne x U hx v₀ hj e f part a₀ G m₀ pieces major
      hΘ good₀ good h₀ hG hp₀ hpG topDim subDim weighted refBudget shapeBudget quality accept
  let t := n
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have n0 : 0 < t := by simpa only [t, ← dim] using (finrank_pos : 0 < finrank ℚ E)
  have pp := NeZero.pos p
  have scale : ((t*p^2 : ℕ) : ℝ) ≤ ((t*p : ℕ) : ℝ)^2 := by
    have h : t*p^2 ≤ (t*p)^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    exact_mod_cast h
  have smallBudget : (32768*((n*p : ℕ) : ℝ)^2*(finrank ℚ E : ℝ))^2 ≤ Θ := by
    rw [dim]
    have le : (32768 : ℝ)*((n : ℝ)*p)^2*n ≤ 131072*(n : ℝ)^3*p^2 := by
      rw [mul_pow]
      nlinarith [show 0 ≤ (n : ℝ)^3*(p : ℝ)^2 by positivity]
    exact (pow_le_pow_left₀ (by positivity) (by simpa only [Nat.cast_mul] using le) 2).trans
      (by exact_mod_cast countBudget)
  obtain ⟨large, axis₀, _⟩ :=
    periodImprovementBudget_of_large (Nat.mul_pos n0 pp) finrank_pos smallBudget
  have axis : 2048*((t*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ) :=
    (by gcongr : 2048*((t*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤
      2048*((t*p : ℕ) : ℝ)^2*(finrank ℚ E : ℝ)^2).trans axis₀
  have tail : 2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*((t*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ := by
    refine le_trans ?_ tailBudget
    have logPos : 0 ≤ Real.log (80*(finrank ℚ E : ℝ)*C.nZ) := by
      apply Real.log_nonneg
      have d : (1 : ℝ) ≤ finrank ℚ E := by
        exact_mod_cast (Nat.succ_le_iff.2 (finrank_pos (R := ℚ) (M := E)))
      have z : (1 : ℝ) ≤ C.nZ := by exact_mod_cast (valid_calculus U hg j hj).one_le_nZ
      calc
        (1 : ℝ) ≤ 80 * 1 * 1 := by norm_num
        _ ≤ _ := by gcongr
    gcongr
  have firstMoment : (17/2)*(4*Real.sqrt (n : ℝ))^2*(p : ℝ)*Real.exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound (n*p) (finrank ℚ E) Θ ≤ 1/8 := by
    rw [dim]
    exact smoothImprovementNoLine_budget pp n0 large countBudget
  let proceed (res : (Fin r → Fin n → ℚ) × WrittenCovariance (n := n) (r := r) ×
      WrittenCovariance (n := n) (r := r)) :=
    smoothImprovementComplete hg (periodImprovementAttempts r n) p Θ T one x e f planeScale m₀.s
      res.2.1 res.2.2 res.1
  have valid (a : AllowedAnswers (WrittenImprovementSig n)) (res) (ready : raw.Out a (some res)) :
      PeriodQuadricResult C Θ (periodQuadricLevel Θ m₀.s) (periodQuadricCenterScale Θ m₀.s)
        (fun i => θ.equivFun.symm (res.1 (e.symm i)))
        (decodeTableauForm θ e res.2.1) (decodeTableauForm θ e res.2.2) :=
    (good (fun q => a (.inl q))).1.sure (some res) (Alg.out_tries (Alg.out_inl.1 ready)) res rfl
  have dx := (periodQuadricScales_spec hΘ good₀.s_pos).1
  have later (a : AllowedAnswers (WrittenImprovementSig n)) (res) (ready : raw.Out a (some res)) :=
    smoothImprovementComplete_spec hz B hB short hT one hOne x U hx v₀ hg hj topDim e f
      res.2.1 res.2.2 res.1 good₀.s_pos lo hi dyadic large axis tail (valid a res ready) dx firstMoment
      laws failure plane accurate (periodImprovementAttempts r n) a
  change (raw.andThen proceed).Abides ans (WrittenImprovementCalls (n*p) Θ D) _ ∧ (raw.andThen proceed).prob (gauss.add laws) (· = none) ≤ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro out pass z mem
    obtain ⟨res,ready,after⟩ := Alg.out_andThen.1 (Option.mem_def.mp mem ▸ pass)
    exact (later ans res ready).1 (some z) after z rfl
  · have qAsks : raw.Asks ans (WrittenImprovementCalls (n*p) Θ D) :=
      Alg.Asks.inl ((good (fun q => ans (.inl q))).1.asks.tries (N := 3))
    apply qAsks.andThen
    intro res o
    exact smoothImprovementComplete_asks hz B hB short hT one hOne x U hx v₀ hg hj topDim e f
      res.2.1 res.2.2 res.1 good₀.s_pos hΘ axis tail (valid ans res o) (periodImprovementAttempts r n) ans
  · have pre : raw.prob (gauss.add laws) (· = none) ≤ (1/8 : ℝ≥0∞) := by
      have h := Alg.prob_tries (N := 3) (good (gauss.ans)).2
      change (Alg.tries 3 Q).prob gauss (· = none) ≤ _ at h
      have eq : (1/2 : ℝ≥0∞)^3 = 1/8 := by
        have a : ENNReal.ofReal (1/2 : ℝ) = 1/2 := by
          norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        have b : ENNReal.ofReal (1/8 : ℝ) = 1/8 := by
          norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)]
        rw [← a, ← ENNReal.ofReal_pow (by norm_num), ← b]
        norm_num
      unfold raw
      rw [Alg.prob_inl, ← eq]
      exact h
    exact Alg.prob_andThen pre fun res ready =>
      (later (gauss.add laws).ans res ready).2.trans (periodImprovementAttempts_spec r n)

end PrimeFiltration
