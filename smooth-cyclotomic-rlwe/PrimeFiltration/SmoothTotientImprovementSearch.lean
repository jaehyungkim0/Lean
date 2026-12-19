import PrimeFiltration.SmoothTotientImprovementAdvance
import PrimeFiltration.PeriodImprovementSearchSpec

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField OneField
open scoped ENNReal

variable {n r u δ g j p Θ D : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E}
    {table : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal E]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 2600000 in
theorem smoothImprovementAdvanceTrial_correct (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (short : ∀ v : Place E, ∑ j, |v (θ j)| ≤ (n*p : ℝ))
    (hT : IsMultiplicationTable θ table) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (bound : r*n ≤ D)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s a₀ : ℚ} (hs : 0 < s) (ha₀ : 1 ≤ a₀) (haΘ : a₀ ≤ Θ)
    (pol : IsPow2 (Θ : ℚ)) (large : 264 ≤ Θ)
    (axisBudget : 2048*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun i => θ.equivFun.symm (χ (e.symm i))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (T : WrittenCovariance (n := n) (r := r))
    (Teq : decodeTableauForm θ e T = (calculus U hg j).L.T)
    (X : WrittenImprovementState n r) (fg : X.FG)
    (J : Submodule E (SST ((2*j) • ω δ g) → E))
    (decode : X.map (periodReadTableau θ e) = ((calculus U hg j).L.intersection J).restrictScalars ℤ)
    {xDeg : ℚ} (dx : 0 < xDeg) (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let C := calculus U hg j
    let read := periodReadTableau θ e
    let H := Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)
    (smoothImprovementAdvanceTrial (hg := hg) p Θ table one x e f a₀ s xDeg T q G χ X).Sure ans
      (fun out => ∀ (z : WrittenImprovementState n r ⊕ WrittenImprovementResult n r), z ∈ out → z.elim
        (fun (Y : WrittenImprovementState n r) => Y.FG ∧ n < finrank ℤ Y ∧ finrank ℤ Y < finrank ℤ X ∧
          (∃ J' ≤ J, Y.map read = (C.L.intersection J').restrictScalars ℤ) ∧
          ∀ y ∈ X.map read, y ≠ 0 → 0 < H.degree (C.L.line y).1 → y ∈ Y.map read)
        (Sum.elim
          (fun (c : WrittenNormalizedMajorant n r) => C.L.IsMajorized ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩ ∧
            c.2.2 = s/(Θ : ℚ)^2)
          (fun y => read y ≠ 0 ∧ C.Pure (read y) ∧ Real.log xDeg ≤ 2*C.L.metric.degree (C.L.line (read y)).1))) := by
  classical
  intro C read H out run z hz'
  let : NeZero (n*p) := ⟨Nat.mul_ne_zero (by
    have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
    exact dim ▸ finrank_pos.ne') (NeZero.ne p)⟩
  obtain ⟨raw, rawOut, post⟩ := smoothImprovementAdvanceTrial_out p Θ table one x e f
    a₀ s xDeg T q G χ X ans (Option.mem_def.mp hz' ▸ run)
  have sound := smoothImprovementTrial_correct hz B hB short hT one hOne x U hx v₀
    hg hj bound e f q G χ hs ha₀ haΘ pol large axisBudget tailBudget quadric X ans
  have rawSound := sound (some raw) rawOut raw (by simp)
  unfold smoothImprovementAdvance at post
  cases raw with
  | inl c =>
    have eq := Option.some.inj post
    subst z
    exact ⟨tableImprovementNormalize_spec (m := n*p) (by simpa only [Nat.cast_mul] using short) hT e C.L T c.1 c.2.1 Teq
      c.2.2 (s/(Θ : ℚ)^2) rawSound.2 rawSound.1,rfl⟩
  | inr Y =>
    have yfg : Y.FG := fg.of_le rawSound.1
    obtain ⟨J', le, exactCut⟩ := smoothImprovementTrial_cut_state hT e f one x a₀ s q G χ
      C.L.toHermitianLattice X J decode ans rawOut
    change (if n < finrank ℤ Y ∧ finrank ℤ Y < finrank ℤ X then some (.inl Y)
      else (tableImprovementEndpointTest (hg := hg) e table T Y xDeg).map
        (fun y => .inr (.inr y))) = some z at post
    split at post
    · rename_i smaller
      have eq := Option.some.inj post
      subst z
      exact ⟨yfg,smaller.1,smaller.2,⟨J',le,exactCut⟩,fun y hy ne pos => (rawSound.2 y hy ne pos).1⟩
    · obtain ⟨y, pass, eq⟩ := Option.map_eq_some_iff.1 post
      subst z
      have same : y = writtenImprovementLineRow Y := by
        dsimp only [tableImprovementEndpointTest] at pass
        split at pass
        · exact (Option.some.inj pass).symm
        · contradiction
      subst y
      have metric : C.L.metric.Over (decodeTableauForm θ e T) := by rw [Teq]; exact C.L.over
      have ⟨rank, pure, degree⟩ :=
        (tableImprovementEndpointTest_iff hT B hB U hg v₀ e T metric J' Y yfg dx exactCut).1 pass
      have hn : 0 < n := by
        rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]
        exact finrank_pos
      have writtenRank := periodImprovementRank_eq θ e Y (C.L.intersection J') exactCut
      rw [show moduleRank (C.L.intersection J') = finrank E J' from C.L.rk_saturatedCut J', rank, one_mul] at writtenRank
      obtain ⟨row, ne⟩ := writtenImprovementLineRow_mem Y yfg (by rw [writtenRank]; exact hn)
      let u := read (writtenImprovementLineRow Y)
      have nonzero : u ≠ 0 := fun h => ne (periodReadTableau_injective θ e (h.trans read.map_zero.symm))
      have mem : u ∈ Y.map read := ⟨_,row,rfl⟩
      rw [exactCut] at mem
      have jMem := (HermitianLattice.mem_intersection C.L.toHermitianLattice |>.1 mem).2
      have span : Submodule.span E {u} = J' := Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).2 jMem) (by rw [rank, finrank_span_singleton nonzero])
      refine ⟨nonzero,pure,?_⟩
      change Real.log xDeg ≤ 2*C.L.metric.degree (C.L.intersection (Submodule.span E {u}))
      rwa [span]

set_option maxHeartbeats 2800000 in
theorem smoothImprovementAdvanceTrial_progress (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (short : ∀ v : Place E, ∑ j, |v (θ j)| ≤ (n*p : ℝ))
    (hT : IsMultiplicationTable θ table) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (bound : r*n ≤ D)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s a₀ : ℚ} (hs : 0 < s) (ha₀ : 1 ≤ a₀) (haΘ : a₀ ≤ Θ)
    (pol : IsPow2 (Θ : ℚ)) (large : 264 ≤ Θ)
    (axisBudget : 2048*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun i => θ.equivFun.symm (χ (e.symm i))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (T : WrittenCovariance (n := n) (r := r))
    (Teq : decodeTableauForm θ e T = (calculus U hg j).L.T)
    (X : WrittenImprovementState n r) (fg : X.FG)
    (J : Submodule E (SST ((2*j) • ω δ g) → E))
    (decode : X.map (periodReadTableau θ e) = ((calculus U hg j).L.intersection J).restrictScalars ℤ)
    (rank : n < finrank ℤ X)
    (dx : 0 < periodQuadricMass Θ s)
    (budget : (17/2)*(4*Real.sqrt (n : ℝ))^2*(p : ℝ)*Real.exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound (n*p) (finrank ℚ E) Θ ≤ 1/8)
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ pol a₀ t a} ≤ failure)
    (caseSplit : let C := calculus U hg j
      let H := Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)
      (∀ W : C.L.Saturated, moduleRank W.1 = 1 → H.degree W.1 ≤ 0) ∨
        ∃ y ∈ X.map (periodReadTableau θ e), y ≠ 0 ∧ 0 < H.degree (C.L.line y).1) :
    (smoothImprovementAdvanceTrial (hg := hg) p Θ table one x e f a₀ s
      (periodQuadricMass Θ s) T q G χ X).prob (gauss.add laws) (· = none) ≤
      15/16 + ENNReal.ofReal failure := by
  classical
  let L := (calculus U hg j).L
  let read := periodReadTableau θ e
  let xDeg := periodQuadricMass Θ s
  have hΘ : 0 < Θ := by omega
  let lawsAll := gauss.add laws
  rcases caseSplit with noLine | ⟨w,wm,wn,positive⟩
  · have h := smoothImprovementTrial_form_prob hz B hB short hT one hOne x U hx v₀ hg hj e f
      q G χ hs hΘ axisBudget tailBudget quadric a₀ pol X laws failure plane large budget noLine
    refine (smoothImprovementAdvanceTrial_prob p Θ table one x e f a₀ s xDeg T q G χ X lawsAll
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
    have h := smoothImprovementTrial_decrease_prob hz B hB short hT one hOne x U hx v₀ hg hj e f
      q G χ hs hΘ axisBudget tailBudget quadric a₀ pol X laws failure plane goodRank
    refine smoothImprovementAdvanceTrial_prob p Θ table one x e f a₀ s xDeg T q G χ X lawsAll
      (fun out => out.elim (fun _ => True) (fun Y => rankOf Y < rankOf X)) _ h ?_
    intro out run good
    cases out with
    | inl c => exact Option.some_ne_none _
    | inr Y =>
      have sound := smoothImprovementTrial_correct hz B hB short hT one hOne x U hx v₀ hg hj bound e f q G χ hs
        ha₀ haΘ pol large axisBudget tailBudget quadric X lawsAll.ans
      have Yspec := sound (some (.inr Y)) run (.inr Y) (by simp)
      obtain ⟨Yle, preserve⟩ := Yspec
      obtain ⟨J', _, yExact⟩ := smoothImprovementTrial_cut_state hT e f one x a₀ s q G χ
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
      unfold smoothImprovementAdvance
      change (if n < finrank ℤ Y ∧ finrank ℤ Y < finrank ℤ X then
        some (Sum.inl Y) else (tableImprovementEndpointTest (hg := hg) e table T Y xDeg).map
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
        have endpoints := tableImprovementEndpointTest_of_witness hT B hB U hg v₀ e T metric J' Y
          (fg.of_le Yle) dx yExact small wmem wn pure degree.le
        change tableImprovementEndpointTest (hg := hg) e table T Y xDeg = some _ at endpoints
        rw [endpoints, Option.map_some]
        exact Option.some_ne_none _

set_option maxHeartbeats 2800000 in
/-- A bounded search returns an improved majorant or an exact pure line.
The failure probability decays exponentially in the batch size. -/
theorem smoothImprovementSearch_spec (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (short : ∀ v : Place E, ∑ j, |v (θ j)| ≤ (n*p : ℝ))
    (hT : IsMultiplicationTable θ table) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (bound : r*n ≤ D)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s a₀ : ℚ} (hs : 0 < s) (ha₀ : 1 ≤ a₀) (haΘ : a₀ ≤ Θ)
    (pol : IsPow2 (Θ : ℚ)) (large : 264 ≤ Θ)
    (axisBudget : 2048*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun i => θ.equivFun.symm (χ (e.symm i))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (T : WrittenCovariance (n := n) (r := r))
    (Teq : decodeTableauForm θ e T = (calculus U hg j).L.T)
    (X : WrittenImprovementState n r) (fg : X.FG)
    (decode : X.map (periodReadTableau θ e) =
      ((calculus U hg j).L.intersection ⊤).restrictScalars ℤ)
    (dx : 0 < periodQuadricMass Θ s)
    (budget : (17/2)*(4*Real.sqrt (n : ℝ))^2*(p : ℝ)*Real.exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound (n*p) (finrank ℚ E) Θ ≤ 1/8)
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ pol a₀ t a} ≤ failure)
    (accurate : failure ≤ 1/32) (attempts : ℕ) (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let C := calculus U hg j
    let xDeg := periodQuadricMass Θ s
    let read := periodReadTableau θ e
    let run := smoothImprovementSearch (hg := hg) attempts p Θ table one x e f a₀ s xDeg T q G χ X
    run.Sure ans (fun out => ∀ (z : WrittenImprovementResult n r), z ∈ out →
      z.elim
        (fun c => C.L.IsMajorized ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩ ∧
          c.2.2 = s/(Θ : ℚ)^2)
        (fun y => read y ≠ 0 ∧ C.Pure (read y) ∧ Real.log xDeg ≤ 2*C.L.metric.degree (C.L.line (read y)).1)) ∧
    run.prob (gauss.add laws) (· = none) ≤ ((r*n : ℕ)+1 : ℝ≥0∞)*(31/32)^attempts := by
  classical
  intro C xDeg read run
  let H := Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)
  let NoLine := ∀ W : C.L.Saturated, moduleRank W.1 = 1 → H.degree W.1 ≤ 0
  let Witness (Y : WrittenImprovementState n r) :=
    ∃ y ∈ Y.map read, y ≠ 0 ∧ 0 < H.degree (C.L.line y).1
  let Invar (Y : WrittenImprovementState n r) :=
    Y.FG ∧ n < finrank ℤ Y ∧
    (∃ J : Submodule E (SST ((2*j) • ω δ g) → E),
      Y.map read = (C.L.intersection J).restrictScalars ℤ) ∧ (NoLine ∨ Witness Y)
  let Goal : WrittenImprovementResult n r → Prop := Sum.elim
    (fun c => C.L.IsMajorized ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩ ∧
      c.2.2 = s/(Θ : ℚ)^2)
    (fun y => read y ≠ 0 ∧ C.Pure (read y) ∧ Real.log xDeg ≤ 2*C.L.metric.degree (C.L.line (read y)).1)
  let step := smoothImprovementAdvanceTrial (hg := hg) p Θ table one x e f a₀ s xDeg T q G χ
  let law := gauss.add laws
  let rank (Y : WrittenImprovementState n r) := finrank ℤ Y
  have initialRank : finrank ℤ X = r*n := by
    refine (periodImprovementRank_eq θ e X (C.L.intersection ⊤) decode).trans ?_
    congr 1
    rw [show moduleRank (C.L.intersection ⊤) = finrank E (⊤ : Submodule E (SST ((2*j) • ω δ g) → E))
      from C.L.rk_saturatedCut ⊤, finrank_top, finrank_fintype_fun_eq_card, ← Fintype.card_congr e, Fintype.card_fin]
  have rTwo : 2 ≤ r := by
    simpa only [← Fintype.card_congr e, Fintype.card_fin] using (valid_calculus U hg j hj).two_le_card
  have hn : 0 < n := by
    rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]
    exact finrank_pos
  have largeX : n < finrank ℤ X := by
    rw [initialRank]
    have h := Nat.mul_le_mul_right n rTwo
    omega
  have init : Invar X := by
    refine ⟨fg,largeX,⟨⊤,decode⟩,?_⟩
    by_cases no : NoLine
    · exact Or.inl no
    · right
      obtain ⟨W, Wrank, pos⟩ : ∃ W : C.L.Saturated, moduleRank W.1 = 1 ∧ 0 < H.degree W.1 := by
        simpa only [NoLine, not_forall, not_imp, not_le, exists_prop] using no
      have neBot : W.1 ≠ ⊥ := by
        intro h
        rw [h,moduleRank_bot] at Wrank
        contradiction
      obtain ⟨w, wm, wn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot neBot
      have span : Submodule.span E {w} = W.span := Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span wm))
        (by change finrank E W.span ≤ _; rw [show finrank E W.span = 1 from Wrank, finrank_span_singleton wn])
      have line : C.L.line w = W := by
        change C.L.saturatedCut (Submodule.span E {w}) = W
        rw [span, HermitianLattice.Saturated.saturatedCut_span]
      have wmem : w ∈ X.map read := by
        rw [decode]
        exact ⟨W.2.le wm,Submodule.mem_top⟩
      exact ⟨w,wmem,wn,line.symm ▸ pos⟩
  have goodStep (a : AllowedAnswers (WrittenImprovementSig n)) (Y : WrittenImprovementState n r) (inv : Invar Y) :
      (step Y).Sure a (fun o => ∀ (z : WrittenImprovementState n r ⊕ WrittenImprovementResult n r), z ∈ o →
        z.elim (fun Y' => Invar Y' ∧ rank Y' < rank Y) Goal) := by
    obtain ⟨fgY,_,⟨J,Yeq⟩,kind⟩ := inv
    have law := smoothImprovementAdvanceTrial_correct hz B hB short hT one hOne x U hx v₀ hg hj bound
      e f q G χ hs ha₀ haΘ pol large axisBudget tailBudget quadric T Teq Y fgY J Yeq dx a
    intro o out z mem
    have cert := law o out z mem
    cases z with
    | inr result => exact cert
    | inl Y' =>
      obtain ⟨fgY',high,drop,⟨J',_,Y'eq⟩,keep⟩ := cert
      refine ⟨⟨fgY',high,⟨J',Y'eq⟩,?_⟩,drop⟩
      rcases kind with no | ⟨y,ym,ne,pos⟩
      · exact Or.inl no
      · exact Or.inr ⟨y,keep y ym ne pos,ne,pos⟩
  have progress (Y : WrittenImprovementState n r) (inv : Invar Y) :
      (step Y).prob law (· = none) ≤ 31/32 := by
    obtain ⟨fgY,rankY,⟨J,Yeq⟩,kind⟩ := inv
    have h := smoothImprovementAdvanceTrial_progress hz B hB short hT one hOne x U hx v₀ hg hj bound
      e f q G χ hs ha₀ haΘ pol large axisBudget tailBudget quadric T Teq Y fgY J Yeq rankY dx
      budget laws failure plane kind
    have ε : ENNReal.ofReal failure ≤ (1/32 : ℝ≥0∞) :=
      (ENNReal.ofReal_le_ofReal accurate).trans_eq (by norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32)])
    calc
      _ ≤ 15/16 + ENNReal.ofReal failure := h
      _ ≤ 15/16 + 1/32 := add_le_add_right ε (15/16)
      _ ≤ 31/32 := by
        have a : ENNReal.ofReal (15/16 : ℝ) = 15/16 := by
          norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 16)]
        have b : ENNReal.ofReal (1/32 : ℝ) = 1/32 := by
          norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32)]
        have c : ENNReal.ofReal (31/32 : ℝ) = 31/32 := by
          norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 32)]
        rw [← a, ← b, ← c, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  change (periodBoundedRankDescent attempts step X).Sure ans (fun o => ∀ z ∈ o, Goal z) ∧ _
  refine ⟨periodBoundedRankDescent_sure attempts step ans Invar Goal (fun Y inv o out z mem => ?_) X init, ?_⟩
  · have cert := goodStep ans Y inv o out z mem
    cases z with
    | inl next => exact cert.1
    | inr result => exact cert
  · have p := periodBoundedRankDescent_prob attempts step law Invar rank (31/32)
      (fun Y inv o out z mem => by
        have cert := goodStep law.ans Y inv o out z mem
        cases z with
        | inl next => exact cert
        | inr result => trivial) progress X init
    have rr : rank X = r*n := initialRank
    rwa [rr] at p

end PrimeFiltration
