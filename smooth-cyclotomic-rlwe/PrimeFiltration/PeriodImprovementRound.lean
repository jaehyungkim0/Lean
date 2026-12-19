import PrimeFiltration.PeriodQuadricProgramSpec
import PrimeFiltration.PeriodImprovementAttempts
import PrimeFiltration.PeriodImprovementBudget
import PrimeFiltration.PeriodImprovementCalls

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField
open scoped ENNReal

/-- A full written improvement round builds its quadric first and then
runs the bounded search from the written Weyl lattice. -/
noncomputable def writtenImprovementRound {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    {hg : g ∈ Set.Ioo 0 δ} {w : AlphaEven hg (2*j) → ℕ}
    (p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (w a) ≃ SST a.1.nu)
    (a₀ s : ℚ) (φ G : WrittenCovariance (n := n) (r := r))
    (pieces : WrittenTableauMajorants n w) (scales : AlphaEven hg (2*j) → ℚ) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementOutput n r δ)) :=
  (Alg.tries 3 (writtenQuadric p Θ cells x e f part φ G s pieces scales)).inl.andThen fun res =>
    writtenImprovementComplete hg (periodImprovementAttempts r n) p Θ cells x e f a₀ s
      res.2.1 res.2.2 res.1

variable {p n r u δ g j D Θ : ℕ} {hg : g ∈ Set.Ioo 0 δ}
  {s : AlphaEven hg (2*j) → ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}
  [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 3000000 in
theorem writtenImprovementRound_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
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
      4 * latticeRoundingTheta p (finrank ℚ E) C.nZ * (2 : ℝ)^C.t ≤ Θ)
    (shapeBudget : let C := calculus U hg j
      32 * periodQuadricErrorFactor p (finrank ℚ E) C.nZ ≤ Θ)
    (quality : let b := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
      6*tableauRoundCount r (cLow δ)*b^2 + 1 ≤ Θ)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ Θ)
    (dyadic : IsPow2 (Θ : ℚ))
    (countBudget : (32768*(p : ℝ)^2*(finrank ℚ E : ℝ))^2 ≤ Θ)
    (tailBudget : let C := calculus U hg j
      2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*(p : ℝ)^2*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ dyadic planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32) (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let C := calculus U hg j
    let run := writtenImprovementRound p Θ (writeCells A) x e f part planeScale m₀.s a₀ G
      pieces (fun a => (major a).s)
    run.Abides ans (WrittenImprovementCalls p Θ D) (fun out => ∀ (z : WrittenImprovementOutput n r δ), z ∈ out →
      z.elim
        (fun c => C.L.IsMajorized ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩ ∧
          c.2.2 = m₀.s/(Θ : ℚ)^2)
        (fun Y => ∃ W : U.lat.Saturated, Y.map (periodReadTableau θ (Equiv.refl _)) =
          W.1.restrictScalars ℤ ∧ moduleRank W.1 = g ∧ Real.log (periodQuadricMass Θ m₀.s : ℝ) ≤
            2*((2*j : ℕ) : ℝ)*U.lat.metric.degree W.1)) ∧
    run.prob (gauss.add laws) (· = none) ≤ 1/8+1/8 := by
  classical
  intro C run
  let Q := writtenQuadric p Θ (writeCells A) x e f part a₀ G m₀.s pieces (fun a => (major a).s)
  let raw := (Alg.tries 3 Q).inl (S' := writtenPlaneSig n)
  have good (accept : AllowedAnswers SamplingAndCoins) :=
    writtenQuadric_spec hz pres size realField x U hx v₀ hj e f part a₀ G m₀ pieces major
      hΘ good₀ good h₀ hG hp₀ hpG topDim subDim weighted refBudget shapeBudget quality accept
  have ⟨large,axis,firstMoment⟩ :=
    periodImprovementBudget_of_large (Fact.out : p.Prime).pos
      (finrank_pos (R := ℚ) (M := E)) countBudget
  let proceed (res : (Fin r → Fin n → ℚ) × WrittenCovariance (n := n) (r := r) ×
      WrittenCovariance (n := n) (r := r)) :=
    writtenImprovementComplete hg (periodImprovementAttempts r n) p Θ (writeCells A) x e f planeScale m₀.s
      res.2.1 res.2.2 res.1
  have valid (a : AllowedAnswers (WrittenImprovementSig n)) (res) (ready : raw.Out a (some res)) :
      PeriodQuadricResult C Θ (periodQuadricLevel Θ m₀.s) (periodQuadricCenterScale Θ m₀.s)
        (fun i => θ.equivFun.symm (res.1 (e.symm i)))
        (decodeTableauForm θ e res.2.1) (decodeTableauForm θ e res.2.2) :=
    (good (fun q => a (.inl q))).1.sure (some res) (Alg.out_tries (Alg.out_inl.1 ready)) res rfl
  have dx := (periodQuadricScales_spec hΘ good₀.s_pos).1
  have later (a : AllowedAnswers (WrittenImprovementSig n)) (res) (ready : raw.Out a (some res)) :=
    writtenImprovementComplete_spec hz pres size realField x U hx v₀ hg hj topDim e f
      res.2.1 res.2.2 res.1 good₀.s_pos lo hi dyadic large axis tailBudget (valid a res ready) dx firstMoment
      laws failure plane accurate (periodImprovementAttempts r n) a
  change (raw.andThen proceed).Abides ans (WrittenImprovementCalls p Θ D) _ ∧ (raw.andThen proceed).prob (gauss.add laws) (· = none) ≤ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro out pass z mem
    obtain ⟨res,ready,after⟩ := Alg.out_andThen.1 (Option.mem_def.mp mem ▸ pass)
    exact (later ans res ready).1 (some z) after z rfl
  · have qAsks : raw.Asks ans (WrittenImprovementCalls p Θ D) :=
      Alg.Asks.inl ((good (fun q => ans (.inl q))).1.asks.tries (N := 3))
    apply qAsks.andThen
    intro res o
    exact writtenImprovementComplete_asks hz pres size realField x U hx v₀ hg hj topDim e f
      res.2.1 res.2.2 res.1 good₀.s_pos hΘ axis tailBudget (valid ans res o) (periodImprovementAttempts r n) ans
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

end PrimeFiltration.OneField
