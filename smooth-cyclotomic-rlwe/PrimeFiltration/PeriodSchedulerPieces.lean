import PrimeFiltration.PeriodComputedShapeModel
import PrimeFiltration.PeriodImprovementOuterAttempts

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Square QL.Descent Matrix Module NumberField

/-- Read the child table in the order of the actual descent calculus. The
empty partition has no weight and the descent does not read its entry. -/
noncomputable def periodSchedulerPieces {n δ g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1)))
    (a : AlphaEven hg (2*j)) : WrittenNormalizedMajorant n (writtenShapeRank a.1.nu) := by
  classical
  exact if h : a = ⊥ then (0,0,0) else children (psetEquiv hg j ⟨a,h⟩)

theorem periodSchedulerPieces_nonempty {n δ g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1)))
    (a : AlphaEven hg (2*j)) (ha : a ≠ ⊥) :
    periodSchedulerPieces hg children a = children (psetEquiv hg j ⟨a,ha⟩) := by
  simp [periodSchedulerPieces, ha]
  rfl

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 2100000 in
theorem periodSchedulerPieces_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℝ} {Θ : ℚ} (P : Setting Const.boot N δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (init : WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω δ g)))
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1)))
    (target : ℚ) :
    let X := periodComputedShapeModel P calibration hz pres size realField U x hx v₀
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

end PrimeFiltration.OneField
