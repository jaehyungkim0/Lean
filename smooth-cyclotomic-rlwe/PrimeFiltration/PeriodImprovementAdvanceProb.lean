import PrimeFiltration.PeriodImprovementAdvanceSpec

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module

open scoped ENNReal

variable {n r u δ g j p Θ D : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 2800000 in
theorem writtenImprovementAdvanceTrial_progress (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (bound : r*n ≤ D)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s a₀ : ℚ} (hs : 0 < s) (ha₀ : 1 ≤ a₀) (haΘ : a₀ ≤ Θ)
    (pol : IsPow2 (Θ : ℚ)) (large : 264 ≤ Θ)
    (axisBudget : 2048*(p : ℝ)^2*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*(p : ℝ)^2*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun i => θ.equivFun.symm (χ (e.symm i))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (T : WrittenCovariance (n := n) (r := r))
    (Teq : decodeTableauForm θ e T = (calculus U hg j).L.T)
    (X : WrittenImprovementState n r) (fg : X.FG)
    (J : Submodule E (SST ((2*j) • ω δ g) → E))
    (decode : X.map (periodReadTableau θ e) = ((calculus U hg j).L.intersection J).restrictScalars ℤ)
    (rank : n < finrank ℤ X)
    (dx : 0 < periodQuadricMass Θ s)
    (budget : 34*(p : ℝ)*Real.exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound p (finrank ℚ E) Θ ≤ 1/8)
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ pol a₀ t a} ≤ failure)
    (caseSplit : let C := calculus U hg j
      let H := Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)
      (∀ W : C.L.Saturated, moduleRank W.1 = 1 → H.degree W.1 ≤ 0) ∨
        ∃ y ∈ X.map (periodReadTableau θ e), y ≠ 0 ∧ 0 < H.degree (C.L.line y).1) :
    (writtenImprovementAdvanceTrial (hg := hg) p Θ (writeCells A) x e f a₀ s
      (periodQuadricMass Θ s) T q G χ X).prob (gauss.add laws) (· = none) ≤
      15/16 + ENNReal.ofReal failure := by
  classical
  let L := (calculus U hg j).L
  let read := periodReadTableau θ e
  let xDeg := periodQuadricMass Θ s
  let table := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
  have hΘ : 0 < Θ := by omega
  let lawsAll := gauss.add laws
  rcases caseSplit with noLine | ⟨w,wm,wn,positive⟩
  · have h := writtenImprovementTrial_form_prob hz pres size realField x U hx v₀ hg hj e f
      q G χ hs hΘ axisBudget tailBudget quadric a₀ pol X laws failure plane large budget noLine
    refine (writtenImprovementAdvanceTrial_prob p Θ (writeCells A) x e f a₀ s xDeg T q G χ X lawsAll
      (fun out => out.isLeft) _ h ?_).trans ?_
    · rintro (c | Y) _ good
      · exact Option.some_ne_none _
      · nomatch good
    · gcongr
      norm_num
  · have xSpan : Submodule.span E (X.map read : Set (SST ((2*j) • ω δ g) → E)) = J := by
      rw [decode]
      exact L.span_saturatedCut J
    have xRank : finrank ℤ X = finrank E J*n := (periodImprovementRank_eq θ e X (L.intersection J) decode).trans
      (congrArg (fun k => k*n) (L.rk_saturatedCut J))
    have jBig : 2 ≤ finrank E J := by
      by_contra! h
      have le : finrank E J*n ≤ n := by
        simpa using Nat.mul_le_mul_right n (show finrank E J ≤ 1 by omega)
      omega
    let rankOf (Y : WrittenImprovementState n r) :=
      finrank E (Submodule.span E (Y.map read : Set (SST ((2*j) • ω δ g) → E)))
    have goodRank : 2 ≤ rankOf X := by dsimp only [rankOf]; rwa [xSpan]
    have h := writtenImprovementTrial_decrease_prob hz pres size realField x U hx v₀ hg hj e f
      q G χ hs hΘ axisBudget tailBudget quadric a₀ pol X laws failure plane goodRank
    refine writtenImprovementAdvanceTrial_prob p Θ (writeCells A) x e f a₀ s xDeg T q G χ X lawsAll
      (fun out => out.elim (fun _ => True) (fun Y => rankOf Y < rankOf X)) _ h ?_
    intro out run good
    cases out with
    | inl c => exact Option.some_ne_none _
    | inr Y =>
      have sound := writtenImprovementTrial_correct hz pres size realField x U hx v₀ hg hj bound e f q G χ hs
        ha₀ haΘ pol large axisBudget tailBudget quadric X lawsAll.ans
      have Yspec := sound (some (.inr Y)) run (.inr Y) (by simp)
      obtain ⟨Yle, preserve⟩ := Yspec
      obtain ⟨J', _, yExact⟩ := writtenImprovementTrial_cut_state hz pres size e f x a₀ s q G χ
        L.toHermitianLattice X J decode lawsAll.ans run
      have yspan : Submodule.span E (Y.map read : Set (SST ((2*j) • ω δ g) → E)) = J' := by
        rw [yExact]
        exact L.span_saturatedCut J'
      have yRank : finrank ℤ Y = finrank E J'*n := (periodImprovementRank_eq θ e Y (L.intersection J') yExact).trans
        (congrArg (fun k => k*n) (L.rk_saturatedCut J'))
      have hJ' : finrank E J' < finrank E J := by
        change rankOf Y < rankOf X at good
        have yEq : rankOf Y = finrank E J' := congrArg (fun S : Submodule E (SST ((2*j) • ω δ g) → E) => finrank E S) yspan
        have xEq : rankOf X = finrank E J := congrArg (fun S : Submodule E (SST ((2*j) • ω δ g) → E) => finrank E S) xSpan
        rwa [yEq,xEq] at good
      have hn : 0 < n := by
        rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]
        exact finrank_pos
      have smaller : finrank ℤ Y < finrank ℤ X := by
        rw [yRank,xRank]
        exact Nat.mul_lt_mul_of_pos_right hJ' hn
      unfold writtenImprovementAdvance
      rw [readPeriodCells_write]
      change (if n < finrank ℤ Y ∧ finrank ℤ Y < finrank ℤ X then
        some (Sum.inl Y) else (writtenImprovementEndpointTest (hg := hg) e table T Y xDeg).map
          (fun y => Sum.inr (Sum.inr y))) ≠ none
      by_cases largeY : n < finrank ℤ Y
      · rw [ite_eq_left ⟨largeY,smaller⟩]
        exact Option.some_ne_none _
      · rw [ite_eq_right (fun h => largeY h.1)]
        have small : finrank E J' ≤ 1 := by
          by_contra! lt
          have le : 2*n ≤ finrank E J'*n := Nat.mul_le_mul_right n (show 2 ≤ finrank E J' by omega)
          omega
        obtain ⟨inY,pure,degree⟩ := preserve w wm wn positive
        rw [yExact] at inY
        have wmem := (HermitianLattice.mem_intersection L.toHermitianLattice |>.1 inY).2
        have metric : L.metric.Over (decodeTableauForm θ e T) := by rw [Teq]; exact L.over
        have endpoints := writtenImprovementEndpointTest_of_witness hz pres size U hg v₀ e T metric J' Y
          (fg.of_le Yle) dx yExact small wmem wn pure degree.le
        change writtenImprovementEndpointTest (hg := hg) e table T Y xDeg = some _ at endpoints
        rw [endpoints, Option.map_some]
        exact Option.some_ne_none _

end PrimeFiltration.OneField
