import PrimeFiltration.SmoothTotientImprovementRound
import PrimeFiltration.PeriodImprovementOuterLogic

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField OneField
open scoped ENNReal

/-- Repeated improvement at fixed child majorants. The number of outer
rounds is bounded by the decreasing logarithmic scale measure. -/
noncomputable def smoothImprovementOuter {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    {hg : g ∈ Set.Ioo 0 δ} {w : AlphaEven hg (2*j) → ℕ}
    (p Θ attempts : ℕ) [NeZero p] {N : ℕ} (D₀ : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (w a) ≃ SST a.1.nu)
    (a₀ target : ℚ) (initial : WrittenNormalizedMajorant n r)
    (pieces : WrittenTableauMajorants n w) (scales : AlphaEven hg (2*j) → ℚ) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementOutput n r δ)) :=
  let improve (c : WrittenNormalizedMajorant n r) :=
    smoothImprovementRound p Θ D₀ T one x e f part a₀ c.2.2 c.1 c.2.1 pieces scales
  periodBoundedRankDescent attempts (writtenImprovementOuterStep Θ target improve) initial

variable {p n r u δ g j D Θ : ℕ} {hg : g ∈ Set.Ioo 0 δ}
  {s : AlphaEven hg (2*j) → ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ E}
  {T : Fin n → Fin n → Fin n → ℚ}
  [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 3400000 in
theorem smoothImprovementOuter_spec (hz : IsPrimitiveRoot ζ p)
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
    (accurate : failure ≤ 1/32)
    (pieces : WrittenTableauMajorants n s) (major : (a : AlphaEven hg (2*j)) → MForm E (SST a.1.nu))
    (good : ∀ a, a ≠ ⊥ → ((calculus U hg j).fil.L a).IsMajorized (major a))
    (hp₀ : ∀ a, a ≠ ⊥ → (pieces a).1.map θ.equivFun.symm = (major a).φ.submatrix (part a) (part a))
    (hpG : ∀ a, a ≠ ⊥ → (pieces a).2.map θ.equivFun.symm = (major a).G.submatrix (part a) (part a))
    (topDim : r*n ≤ D) (subDim : ∀ a, a ≠ ⊥ → s a*n ≤ D)
    {target : ℚ} (tpos : 0 < target)
    (weighted : let C := calculus U hg j
      ∑ a with a ≠ ⊥, ((C.w a : ℚ) : ℝ)*Real.sqrt (major a).s ≤ target)
    (init : WrittenNormalizedMajorant n r)
    (ready : (calculus U hg j).L.IsMajorized
      ⟨decodeTableauForm θ e init.1, decodeTableauForm θ e init.2.1, init.2.2⟩)
    (attempts : ℕ) (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let C := calculus U hg j
    let stop := (Θ : ℚ)^22*target
    let run := smoothImprovementOuter p Θ attempts D₀ T one x e f part planeScale target init
      pieces (fun a => (major a).s)
    run.Abides ans (WrittenImprovementCalls (n*p) Θ D) (fun out => ∀ (a : WrittenImprovementOutput n r δ), a ∈ out →
      a.elim
        (fun c => C.L.IsMajorized ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩ ∧
          c.2.2 ≤ stop)
        (fun Y => ∃ W : U.lat.Saturated, Y.map (periodReadTableau θ (Equiv.refl _)) =
          W.1.restrictScalars ℤ ∧ moduleRank W.1 = g ∧ Real.log (target : ℝ) ≤
            2*((2*j : ℕ) : ℝ)*U.lat.metric.degree W.1)) ∧
    run.prob (gauss.add laws) (· = none) ≤
      (periodImprovementScaleMeasure init.2.2 stop + 1 : ℝ≥0∞)*(1/8+1/8)^attempts := by
  classical
  intro C stop run
  let L := C.L
  let m (c : WrittenNormalizedMajorant n r) : MForm E (SST ((2*j) • ω δ g)) :=
    ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩
  let Good := fun c => L.IsMajorized (m c)
  let Flag (level : ℚ) (Y : Submodule ℤ (Fin δ → Fin n → ℚ)) :=
    ∃ W : U.lat.Saturated, Y.map (periodReadTableau θ (Equiv.refl _)) = W.1.restrictScalars ℤ ∧
      moduleRank W.1 = g ∧ Real.log (level : ℝ) ≤ 2*((2*j : ℕ) : ℝ)*U.lat.metric.degree W.1
  let Goal : WrittenImprovementOutput n r δ → Prop :=
    Sum.elim (fun c => Good c ∧ c.2.2 ≤ stop) (Flag target)
  let round (c : WrittenNormalizedMajorant n r) := smoothImprovementRound p Θ D₀ T one x e f part planeScale c.2.2 c.1 c.2.1 pieces (fun a => (major a).s)
  let step := writtenImprovementOuterStep Θ target round
  let measure (c : WrittenNormalizedMajorant n r) := periodImprovementScaleMeasure c.2.2 stop
  let law := gauss.add laws
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have n0 : 0 < n := dim ▸ finrank_pos
  have large : 264 ≤ (131072*n^3*p^2)^2 := by
    have a : 1 ≤ n^3 := Nat.one_le_pow _ _ n0
    have b : 1 ≤ p^2 := Nat.one_le_pow _ _ (NeZero.pos p)
    exact (show 264 ≤ 131072^2 by decide).trans
      (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _ (by omega : 0 < n^3)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < p^2))) 2)
  have Tlarge := large.trans countBudget
  have positive : 0 < Θ := by omega
  have ratPos : (0 : ℚ) < Θ := Nat.cast_pos.2 positive
  have two : 2 ≤ Θ := by omega
  have readEq (B : WrittenCovariance (n := n) (r := r)) :
      B.map θ.equivFun.symm = (decodeTableauForm θ e B).submatrix e e := by
    ext i k
    simp only [decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, e.symm_apply_apply]
  have ok (a : AllowedAnswers (WrittenImprovementSig n)) (c : WrittenNormalizedMajorant n r)
      (hc : Good c) (above : ¬c.2.2 ≤ stop) :=
    smoothImprovementRound_spec hz B hB short D₀ cols boundBasis hT one hOne x U hx v₀ hj e f part c.1 c.2.1
      (m c) pieces major positive hc good (readEq c.1) (readEq c.2.1) hp₀ hpG topDim subDim
      (by
        refine weighted.trans ?_
        apply Rat.cast_le.2
        apply (le_div_iff₀ (pow_pos ratPos 22)).2
        rw [mul_comm]
        exact le_of_lt (lt_of_not_ge above))
      refBudget shapeBudget quality lo hi dyadic countBudget tailBudget laws failure plane accurate a
  have monoFlag {x y Y} (xpos : 0 < x) (le : x ≤ y) (h : Flag y Y) : Flag x Y := by
    obtain ⟨W,hW,rk,deg⟩ := h
    exact ⟨W,hW,rk,(Real.log_le_log (Rat.cast_pos.2 xpos) (Rat.cast_le.2 le)).trans deg⟩
  have valid (a : AllowedAnswers (WrittenImprovementSig n)) (c) (hc : Good c) :=
    writtenImprovementOuterStep_sure Θ target round a Good Flag monoFlag two tpos c hc
      (fun above => (ok a c hc above).1.sure)
  have prob (c) (hc : Good c) : (step c).prob law (· = none) ≤ 1/8+1/8 :=
    writtenImprovementOuterStep_prob Θ target round law c _ fun above => (ok law.ans c hc above).2
  change (periodBoundedRankDescent attempts step init).Abides ans (WrittenImprovementCalls (n*p) Θ D)
    (fun out => ∀ a ∈ out, Goal a) ∧ _
  refine ⟨⟨periodBoundedRankDescent_sure attempts step ans Good Goal (fun c hc o pass v mem => ?_) init ready,?_⟩,?_⟩
  · have cert := valid ans c hc o pass v mem
    cases v with
    | inl next => exact cert.1
    | inr done => exact cert
  · unfold periodBoundedRankDescent
    refine Alg.Asks.loop Good ready ?_ ?_
    · intro c c' hc next
      exact (valid ans c hc (some (.inl c')) (periodBoundedRankBody_continue next) (.inl c') rfl).1
    · intro c hc
      have one : (step c).Asks ans (WrittenImprovementCalls (n*p) Θ D) := by
        unfold step writtenImprovementOuterStep
        split
        · exact Alg.Asks.pure
        · rename_i above
          exact (ok ans c hc above).1.asks.bind fun _ _ => Alg.Asks.pure
      unfold periodBoundedRankBody
      exact (one.tries (N := attempts)).bind fun _ _ => Alg.Asks.pure
  · exact periodBoundedRankDescent_prob attempts step law Good measure (1/8+1/8)
      (fun c hc o pass v mem => by
        have cert := valid law.ans c hc o pass v mem
        cases v with
        | inl next => exact cert
        | inr done => trivial) prob init ready

end PrimeFiltration
