import PrimeFiltration.PeriodRelativePlaneInput
import PrimeFiltration.PeriodModificationRecodeCost

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- A child input and the coordinates needed to transport its answer. -/
noncomputable def periodRelativePlaneRecode {n m : ℕ} [NeZero n] [NeZero m]
    (p : ℕ) (lower upper : List (List ℕ)) (x : WrittenLattice m 2) :
    Σ d : ℕ, (Fin d → Fin m) ×
      (Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ) × WrittenLattice n (2*d)) :=
  let out := periodRelativePlaneInput (n := n) p lower upper x
  ⟨out.1, out.2.1, periodModificationRecode (periodMultiplicationTable p (readPeriodCells n lower))
    out.2.2.2 out.2.2.1⟩

variable {p n m : ℕ} [Fact p.Prime] [NeZero n] [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K} [IsTotallyReal L]
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L}
    {A : Fin n → Finset (ZMod p)} {B : Fin m → Finset (ZMod p)}

theorem periodRelativePlaneRecode_spec (hz : IsPrimitiveRoot ζ p) (h : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sA : ∀ i, (A i).card = finrank F K) (sB : ∀ i, (B i).card = finrank L K)
    (x : WrittenLattice m 2) (M : HermitianLattice L (Fin 2)) (rank : M.rank = 2)
    (hx : IsEncodingOf β x M) :
    letI : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let out := periodRelativePlaneRecode (n := n) p (writeCells A) (writeCells B) x
    let G := x.2.map β.equivFun.symm
    let R := out.2.2.1.map α.equivFun.symm
    ∃ b : Basis (Fin out.1) F L, (∀ i, b i = β (out.2.1 i)) ∧
      ∃ (inj : Function.Injective R.mulVec) (U : LatData F (Fin (2*out.1))),
        U.lat = (periodRelativeRestriction (periodRelativePlaneBasis b) M G hx.2.2).pull R inj ∧
        IsEncodingOf α out.2.2.2 U.lat := by
  intro out G R
  let : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion h)
  let input := periodRelativePlaneInput (n := n) p (writeCells A) (writeCells B) x
  obtain ⟨b,hb,hX,hW⟩ := periodRelativePlaneInput_spec hz h hA hB sA sB x M hx
  let N := periodRelativeRestriction (periodRelativePlaneBasis b) M G hx.2.2
  have dEq : finrank F L = input.1 := (finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have rkN : N.rank = 2*input.1 := by
    rw [show N.rank = _ from periodRelativeRestriction_rank (periodRelativePlaneBasis b) M G hx.2.2,
      dEq, rank, Nat.mul_comm]
  let : N.Full := ⟨Submodule.eq_top_of_finrank_eq (rkN.trans (by
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin]))⟩
  have Gram : N.metric.Over (input.2.2.2.map α.equivFun.symm) := by
    rw [hW]
    exact Metric.over_ofE _ _
  obtain ⟨hR,U,hU,henc⟩ := periodFullGroupRecode_spec hz hA sA N _ Gram _ hX
  have hRec : out.2.2 = periodModificationRecode (periodMultiplicationTable p
      (fun a => (A a).image ZMod.val)) input.2.2.2 input.2.2.1 := by
    unfold out periodRelativePlaneRecode input
    rw [readPeriodCells_write]
  have solution (Y : Matrix (Fin (2*input.1)) (Fin (2*input.1)) (Fin n → ℚ) ×
      WrittenLattice n (2*input.1))
      (eq : Y = periodModificationRecode (periodMultiplicationTable p
        (fun a => (A a).image ZMod.val)) input.2.2.2 input.2.2.1) :
      ∃ (inj : Function.Injective (Y.1.map α.equivFun.symm).mulVec)
        (V : LatData F (Fin (2*input.1))),
        V.lat = N.pull (Y.1.map α.equivFun.symm) inj ∧ IsEncodingOf α Y.2 V.lat := by
    subst Y
    exact ⟨hR,U,hU,henc⟩
  exact ⟨b,hb,solution out.2.2 hRec⟩

end PrimeFiltration.OneField
