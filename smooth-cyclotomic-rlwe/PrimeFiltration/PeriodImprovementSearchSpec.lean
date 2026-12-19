import PrimeFiltration.PeriodImprovementAdvanceProb

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module

open scoped ENNReal

variable {n r u δ g j p Θ D : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 2800000 in
/-- A bounded search returns an improved majorant or an exact pure line.
The failure probability decays exponentially in the batch size. -/
theorem writtenImprovementSearch_spec (hz : IsPrimitiveRoot ζ p)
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
    (decode : X.map (periodReadTableau θ e) =
      ((calculus U hg j).L.intersection ⊤).restrictScalars ℤ)
    (dx : 0 < periodQuadricMass Θ s)
    (budget : 34*(p : ℝ)*Real.exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound p (finrank ℚ E) Θ ≤ 1/8)
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ pol a₀ t a} ≤ failure)
    (accurate : failure ≤ 1/32) (attempts : ℕ) (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let C := calculus U hg j
    let xDeg := periodQuadricMass Θ s
    let read := periodReadTableau θ e
    let run := writtenImprovementSearch (hg := hg) attempts p Θ (writeCells A) x e f a₀ s xDeg T q G χ X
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
  let step := writtenImprovementAdvanceTrial (hg := hg) p Θ (writeCells A) x e f a₀ s xDeg T q G χ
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
    have law := writtenImprovementAdvanceTrial_correct hz pres size realField x U hx v₀ hg hj bound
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
    have h := writtenImprovementAdvanceTrial_progress hz pres size realField x U hx v₀ hg hj bound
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

end PrimeFiltration.OneField
