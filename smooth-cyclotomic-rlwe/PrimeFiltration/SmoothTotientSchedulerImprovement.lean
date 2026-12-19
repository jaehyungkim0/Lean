import PrimeFiltration.SmoothTotientImprovementOuter
import PrimeFiltration.TableShapeModel
import PrimeFiltration.PeriodSchedulerImprovement

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Square QL.Descent Matrix Module NumberField OneField
open scoped ENNReal

/-- The typed scheduler request is sent to the written improvement
unchanged, with its nonempty children put in the calculus order. -/
noncomputable def smoothSchedulerImprovementRaw [Part3.Apps] [Pow2Rule] {n δ g j : ℕ}
    (hg : g ∈ Set.Ioo 0 δ) (p Θ : ℕ) [NeZero p] {D₀ : ℕ} (D : Matrix (Fin D₀) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (planeScale target : ℚ)
    (init : WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω δ g)))
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1))) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementOutput n (writtenShapeRank ((2*j) • ω δ g)) δ)) :=
  let pieces := periodSchedulerPieces hg children
  let attempts := periodImprovementOuterAttempts init.2.2 ((Θ : ℚ)^22*target)
  smoothImprovementOuter p Θ attempts D T one x (Enumeration.equiv (SST ((2*j) • ω δ g)))
    (Enumeration.equiv (SST (j • ω δ g))) (fun a => Enumeration.equiv (SST a.1.nu))
    planeScale target init (fun a => ((pieces a).1,(pieces a).2.1)) (fun a => (pieces a).2.2)

variable {p n δ D Θ : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal F]

set_option maxHeartbeats 2100000 in
omit [IsCyclotomicExtension {p} ℚ K] [NeZero p] in
theorem tableSchedulerPieces_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℝ} {Θ : ℚ} (P : Setting Const.boot N δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (row : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (((n*p : ℕ) : ℝ)))
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (init : WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω δ g)))
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1)))
    (target : ℚ) :
    let X := tableComputedShapeModel P calibration (m₁ := n*p) row B hB hT one hOne U x hx v₀
    let pieces := periodSchedulerPieces hg children
    let dec (a : AlphaEven hg (2*j)) := (decodeWeylMajorant θ ⟨a.1.nu,pieces a⟩).2
    let C := calculus U hg j
    X.DescOk ⟨(g,j),init,children,target⟩ →
      (∀ a, a ≠ ⊥ → (C.fil.L a).IsMajorized (dec a)) ∧
        (∑ a with a ≠ ⊥, ((C.w a : ℚ) : ℝ) * Real.sqrt (dec a).s) ≤ (target : ℝ) := by
  classical
  intro X pieces dec C good
  have sub (a : AlphaEven hg (2*j)) (ha : a ≠ ⊥) :
      (C.fil.L a).IsMajorized (dec a) := by
    have c := good.pieces (psetEquiv hg j ⟨a,ha⟩)
    change (U.weylN _).IsMajorized ((decodeWeylMajorant θ ⟨_,children (psetEquiv hg j ⟨a,ha⟩)⟩).2) at c
    change (U.weylN _).IsMajorized ((decodeWeylMajorant θ ⟨_,periodSchedulerPieces hg children a⟩).2)
    rw [periodSchedulerPieces_nonempty hg children a ha]
    exact c
  refine ⟨sub,le_trans (le_of_eq ?_) good.hyp⟩
  rw [Finset.sum_subtype (p := (· ≠ ⊥)) _ (by simp)]
  refine Fintype.sum_equiv (psetEquiv hg j) _ _ fun a => ?_
  change ((C.w a.1 : ℚ) : ℝ) * Real.sqrt (dec a.1).s =
    periodSchedulerWeight δ g j (psetEquiv hg j a).1 *
      Real.exp ((decodeWeylMajorant θ ⟨_,children (psetEquiv hg j a)⟩).2.logBound / 2)
  rw [periodSchedulerWeight_calculus U hg a.1]
  have root : Real.sqrt ((dec a.1).s : ℝ) = Real.exp ((dec a.1).logBound / 2) := by
    rw [Real.exp_half]
    exact congrArg Real.sqrt (sub a.1 a.2).exp_logBound.symm
  rw [root]
  change _ * Real.exp ((decodeWeylMajorant θ ⟨_,periodSchedulerPieces hg children a.1⟩).2.logBound / 2) = _
  rw [periodSchedulerPieces_nonempty hg children a.1 a.2]
  rfl

set_option maxHeartbeats 2550000 in
theorem smoothSchedulerImprovementRaw_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℝ} (P : Setting Const.boot N δ η) (calibration : P.cQ = 22 * Real.log (Θ : ℚ))
    (hz : IsPrimitiveRoot ζ p)
    (row : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (((n*p : ℕ) : ℝ)))
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) j, |v (B j : F)| ≤ p)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (init : WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω δ g)))
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1)))
    (target : ℚ) (budget : PeriodSchedulerImprovementBudget (n*p) n δ g j (writtenShapeRank ((2*j) • ω δ g)) Θ)
    (count : (131072*n^3*p^2)^2 ≤ Θ)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ Θ) (dyadic : IsPow2 (Θ : ℚ))
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ dyadic planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32)
    (topDim : writtenShapeRank ((2*j) • ω δ g)*n ≤ D)
    (subDim : ∀ a : Pset δ g j, writtenShapeRank (nuOf g (2*j) a.1)*n ≤ D)
    (answers : AllowedAnswers (WrittenImprovementSig n)) :
    let X := tableComputedShapeModel P calibration (m₁ := n*p) row B hB hT one hOne U x hx v₀
    X.DescOk ⟨(g,j),init,children,target⟩ →
    let run := smoothSchedulerImprovementRaw hg p Θ D₀ T one x planeScale target init children
    run.Abides answers (WrittenImprovementCalls (n*p) Θ D) (fun out => ∀ a ∈ out,
      a.elim (fun c => X.descAns ⟨(g,j),init,children,target⟩ (.inl c))
        (fun Y => ∃ h : ∃ W : U.lat.Saturated, Y.map (periodReadTableau θ (Equiv.refl _)) =
          W.1.restrictScalars ℤ, X.descAns ⟨(g,j),init,children,target⟩ (.inr ⟨Y,h⟩))) ∧
      run.prob (gauss.add laws) (· = none) ≤ 1/8 := by
  intro X input run
  let pieces := periodSchedulerPieces hg children
  let major (a : AlphaEven hg (2*j)) := (decodeWeylMajorant θ ⟨a.1.nu,pieces a⟩).2
  let f (a : AlphaEven hg (2*j)) := Enumeration.equiv (SST a.1.nu)
  let W (a : AlphaEven hg (2*j)) := ((pieces a).1,(pieces a).2.1)
  let s := init.2.2
  let stop := (Θ : ℚ)^22*target
  have nf : n = finrank ℚ F := (Fintype.card_fin n).symm.trans (finrank_eq_card_basis θ).symm
  let wide := n*p
  have numeric : PeriodSchedulerImprovementBudget wide n δ g j
      (writtenShapeRank ((2*j) • ω δ g)) Θ := budget
  have b₁ := numeric.rounding
  have b₂ := numeric.shape
  have b₃ : 6 * tableauRoundCount (writtenShapeRank ((2*j) • ω δ g)) (cLow δ) *
      sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)^2 + 1 ≤ Θ := by
    exact_mod_cast budget.sketch
  have b₅ := numeric.tail
  rw [nf] at b₁ b₂ b₅
  have child := tableSchedulerPieces_spec P calibration row B hB hT one hOne U x hx v₀ hg init children target input
  have φ (a : AlphaEven hg (2*j)) (_ : a ≠ ⊥) :
      (W a).1.map θ.equivFun.symm = (major a).φ.submatrix (f a) (f a) := by
    ext i j
    simp [W,major,f,decodeWeylMajorant,decodeTableauForm]
  have G (a : AlphaEven hg (2*j)) (_ : a ≠ ⊥) :
      (W a).2.map θ.equivFun.symm = (major a).G.submatrix (f a) (f a) := by
    ext i j
    simp [W,major,f,decodeWeylMajorant,decodeTableauForm]
  have hsub (a : AlphaEven hg (2*j)) (ha : a ≠ ⊥) : writtenShapeRank a.1.nu*n ≤ D :=
    subDim (psetEquiv hg j ⟨a,ha⟩)
  have hj : 2 ≤ j := by have e := input.four_le; change 4 ≤ 2*j at e; omega
  have tp : 0 < target := Rat.cast_pos.1 input.pow.pos
  obtain ⟨spec,fail⟩ := smoothImprovementOuter_spec hz B hB (by simpa only [Nat.cast_mul] using row) D₀ cols short hT one hOne x U hx v₀ hj
    (Enumeration.equiv (SST ((2*j) • ω δ g))) (Enumeration.equiv (SST (j • ω δ g)))
    f b₁ b₂ b₃ lo hi dyadic count b₅ laws failure plane accurate W major child.1 φ G topDim hsub tp
    child.2 init input.maj (periodImprovementOuterAttempts s stop) answers
  refine ⟨⟨?_,spec.asks⟩, fail.trans (periodImprovementOuterAttempts_spec s stop)⟩
  intro out ho a ha
  have ok := spec.sure out ho a ha
  cases a with
  | inl c =>
    obtain ⟨major, bound⟩ := ok
    intro _
    refine ⟨major,?_⟩
    have log := Real.log_le_log (Rat.cast_pos.2 major.s_pos) (Rat.cast_le.2 bound)
    have th : 0 < (Θ : ℝ) := by exact_mod_cast dyadic.pos
    push_cast at log
    rw [Real.log_mul (pow_ne_zero _ th.ne') (Rat.cast_pos.2 tp).ne', Real.log_pow] at log
    change Real.log (c.2.2 : ℝ) ≤ Real.log (target : ℝ) + P.cQ
    rw [calibration, Rat.cast_natCast]
    push_cast at log
    linarith only [log]
  | inr Y =>
    obtain ⟨Z,hZ,rank,degree⟩ := ok
    let M : WrittenSaturated θ U.lat := ⟨Y,Z,hZ⟩
    refine ⟨M.2,fun _ => ?_⟩
    change U.lat.degree.rk M.read = g ∧ Real.log (target : ℝ) ≤
      2*((2*j : ℕ) : ℝ)*U.lat.degree.deg M.read
    rw [M.read_eq Z hZ]
    exact ⟨rank,degree⟩

end PrimeFiltration
