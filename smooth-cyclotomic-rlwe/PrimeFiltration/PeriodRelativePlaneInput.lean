import PrimeFiltration.PeriodRelativeSelectedBasis
import PrimeFiltration.PeriodRelativePlaneGroup
import PrimeFiltration.PeriodRelativePlaneGram
import PrimeFiltration.PeriodFullGroupRecode

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- The written relative restriction before choosing its canonical
pseudo-basis. This retains the actual integer group and field Gram matrix. -/
noncomputable def periodRelativePlaneInput {n m : ℕ} [NeZero n] [NeZero m]
    (p : ℕ) (lower upper : List (List ℕ)) (x : WrittenLattice m 2) :
    Σ d : ℕ, (Fin d → Fin m) ×
      (Submodule ℤ (Fin (2*d) → Fin n → ℚ) × Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ)) :=
  let A := readPeriodCells n lower
  let B := readPeriodCells m upper
  let T := periodMultiplicationTable p B
  let E := periodInclusionMatrix p A B
  let D := periodSharpRows p n lower
  let rows := periodRelativeBlocks T E
  let S := periodRelativeSelection rows
  let ids := periodSelectedIndices S
  let P := periodRelativeFrameInv rows ids
  ⟨S.card, ids, periodRelativePlaneGroup P x, periodRelativePlaneGram T E D ids x.2⟩

theorem periodRelativePlaneInput_poly {Γ : Ctx} {p n m : Γ.ι → ℕ} [∀ i, NeZero (n i)]
    [∀ i, NeZero (m i)] {lower upper : Γ.ι → List (List ℕ)} {x : ∀ i, WrittenLattice (m i) 2}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hm : PolyU Γ m)
    (hlo : Poly Γ lower) (hup : Poly Γ upper) (hx : Poly Γ x) :
    Poly Γ fun i => periodRelativePlaneInput (n := n i) (p i) (lower i) (upper i) (x i) := by
  have lowC := readPeriodCells_poly hn hlo
  have upC := readPeriodCells_poly hm hup
  have t := periodMultiplicationTable_poly hp upC
  have e := periodInclusionMatrix_poly hp lowC upC
  have dual := periodSharpRows_poly hp hn hlo
  have rows := periodRelativeBlocks_poly hn hm t e
  have sel := periodRelativeSelection_poly hn hm rows
  have id := periodSelectedIndices_poly hm sel
  have d := sel.finset_card
  have P := periodRelativeFrameInv_poly hn hm d rows id
  have W := periodRelativePlaneGroup_poly d hn hm P hx
  have G := periodRelativePlaneGram_poly hn hm d t e dual id hx.snd
  exact Poly.sigma_mk (τ := fun i d => (Fin d → Fin (m i)) ×
    (Submodule ℤ (Fin (2*d) → Fin (n i) → ℚ) ×
      Matrix (Fin (2*d)) (Fin (2*d)) (Fin (n i) → ℚ))) d.toPoly (id.mk (W.mk G))

variable {p n m : ℕ} [Fact p.Prime] [NeZero n] [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K}
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L}
    {A : Fin n → Finset (ZMod p)} {B : Fin m → Finset (ZMod p)}

/-- The written restriction has the genuine module, the relative-trace
metric, and a basis made of the selected absolute periods. -/
theorem periodRelativePlaneInput_spec (hz : IsPrimitiveRoot ζ p) (h : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sA : ∀ i, (A i).card = finrank F K) (sB : ∀ i, (B i).card = finrank L K)
    (x : WrittenLattice m 2) (M : HermitianLattice L (Fin 2)) (hx : IsEncodingOf β x M) :
    letI : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let out := periodRelativePlaneInput (n := n) p (writeCells A) (writeCells B) x
    ∃ b : Basis (Fin out.1) F L,
      (∀ i, b i = β (out.2.1 i)) ∧
      (out.2.2.1.map (periodReadTableau α (Equiv.refl (Fin (2*out.1)))) =
        (resMod (periodRelativePlaneBasis b) M.carrierModule).restrictScalars ℤ) ∧
      out.2.2.2.map α.equivFun.symm =
        periodRelativeTraceGram (periodRelativePlaneBasis b) (x.2.map β.equivFun.symm) := by
  intro out
  let : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion h)
  let T := periodMultiplicationTable p (fun k => (B k).image ZMod.val)
  let E := periodInclusionMatrix p (fun k => (A k).image ZMod.val) (fun k => (B k).image ZMod.val)
  let rows := periodRelativeBlocks T E
  let S := periodRelativeSelection rows
  let ids := periodSelectedIndices S
  have output : out =
      ⟨S.card, ids, periodRelativePlaneGroup (periodRelativeFrameInv rows ids) x,
        periodRelativePlaneGram T E (periodSharpRows p n (writeCells A)) ids x.2⟩ := by
    unfold out periodRelativePlaneInput
    rw [readPeriodCells_write, readPeriodCells_write]
  rw [output]
  obtain ⟨b,hb⟩ := periodSelectedIndices_basis β S (periodRelativePeriodSelection_spec hz h hA hB sB)
  have rowSpec (j : Fin m) (a : Fin n) :
      β.equivFun.symm (rows (finProdFinEquiv (j,a))) = α a • β j := by
    rw [Algebra.smul_def]
    exact periodRelativeBlocks_spec hz h hA hB sB j a
  exact ⟨b,hb,periodRelativePlaneGroup_spec α β b rows ids hb rowSpec x M hx,
    periodRelativePlaneGram_spec hz h hA hB sA sB ids x.2 b hb⟩

end PrimeFiltration.OneField
