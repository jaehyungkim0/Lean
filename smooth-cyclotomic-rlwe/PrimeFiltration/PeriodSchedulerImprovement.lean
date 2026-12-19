import PrimeFiltration.PeriodSchedulerPieces
import PrimeFiltration.PeriodSchedulerImprovementBudget

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Square QL.Descent Matrix Module NumberField
open scoped ENNReal

/-- The typed scheduler request is sent to the written improvement
unchanged, with its nonempty children put in the calculus order. -/
noncomputable def periodSchedulerImprovementRaw [Part3.Apps] [Pow2Rule] {n δ g j : ℕ}
    (hg : g ∈ Set.Ioo 0 δ) (p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (planeScale target : ℚ)
    (init : WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω δ g)))
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1))) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementOutput n (writtenShapeRank ((2*j) • ω δ g)) δ)) :=
  let pieces := periodSchedulerPieces hg children
  let attempts := periodImprovementOuterAttempts init.2.2 ((Θ : ℚ)^22*target)
  writtenImprovementOuter p Θ attempts cells x (Enumeration.equiv (SST ((2*j) • ω δ g)))
    (Enumeration.equiv (SST (j • ω δ g))) (fun a => Enumeration.equiv (SST a.1.nu))
    planeScale target init (fun a => ((pieces a).1,(pieces a).2.1)) (fun a => (pieces a).2.2)

variable {p n δ D Θ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 2550000 in
theorem periodSchedulerImprovementRaw_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℝ} (P : Setting Const.boot N δ η) (calibration : P.cQ = 22 * Real.log (Θ : ℚ))
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (init : WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω δ g)))
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1)))
    (target : ℚ) (budget : PeriodSchedulerImprovementBudget p n δ g j (writtenShapeRank ((2*j) • ω δ g)) Θ)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ Θ) (dyadic : IsPow2 (Θ : ℚ))
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ dyadic planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32)
    (topDim : writtenShapeRank ((2*j) • ω δ g)*n ≤ D)
    (subDim : ∀ a : Pset δ g j, writtenShapeRank (nuOf g (2*j) a.1)*n ≤ D)
    (answers : AllowedAnswers (WrittenImprovementSig n)) :
    let X := periodComputedShapeModel P calibration hz pres size realField U x hx v₀
    X.DescOk ⟨(g,j),init,children,target⟩ →
    let run := periodSchedulerImprovementRaw hg p Θ (writeCells A) x planeScale target init children
    run.Abides answers (WrittenImprovementCalls p Θ D) (fun out => ∀ a ∈ out,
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
  have b₁ := budget.rounding
  have b₂ := budget.shape
  have b₃ : 6 * tableauRoundCount (writtenShapeRank ((2*j) • ω δ g)) (cLow δ) *
      sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)^2 + 1 ≤ Θ := by
    exact_mod_cast budget.sketch
  have b₄ := budget.count
  have b₅ := budget.tail
  rw [nf] at b₁ b₂ b₄ b₅
  have child := periodSchedulerPieces_spec P calibration hz pres size realField U x hx v₀ hg init children target input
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
  obtain ⟨spec,fail⟩ := writtenImprovementOuter_spec hz pres size realField x U hx v₀ hj
    (Enumeration.equiv (SST ((2*j) • ω δ g))) (Enumeration.equiv (SST (j • ω δ g)))
    f b₁ b₂ b₃ lo hi dyadic b₄ b₅ laws failure plane accurate W major child.1 φ G topDim hsub tp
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

end PrimeFiltration.OneField
