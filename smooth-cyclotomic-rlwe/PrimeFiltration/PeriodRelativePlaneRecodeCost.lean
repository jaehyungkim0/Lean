import PrimeFiltration.PeriodRelativePlaneRecode

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Canonical child input and the frame to transport its answer, in the
same written-input polynomial context as the relative coordinate solver. -/
theorem periodRelativePlaneRecode_poly {Γ : Ctx} {p n m : Γ.ι → ℕ} [∀ i, NeZero (n i)]
    [∀ i, NeZero (m i)] [∀ i, Fact (p i).Prime]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F L : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (L i)]
    {α : ∀ i, Basis (Fin (n i)) ℚ (F i)} {β : ∀ i, Basis (Fin (m i)) ℚ (L i)}
    {A : ∀ i, Fin (n i) → Finset (ZMod (p i))} {B : ∀ i, Fin (m i) → Finset (ZMod (p i))}
    {x : ∀ i, WrittenLattice (m i) 2} {M : ∀ i, HermitianLattice (L i) (Fin 2)}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hm : PolyU Γ m)
    (hlo : Poly Γ fun i => writeCells (A i)) (hup : Poly Γ fun i => writeCells (B i)) (hx : Poly Γ x)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (incl : ∀ i, F i ≤ L i)
    (hA : ∀ i, IsPeriodPresentation (ζ i) (F i) (α i) (A i))
    (hB : ∀ i, IsPeriodPresentation (ζ i) (L i) (β i) (B i))
    (sA : ∀ i j, (A i j).card = finrank (F i) (K i))
    (sB : ∀ i j, (B i j).card = finrank (L i) (K i))
    (rank : ∀ i, (M i).rank = 2) (enc : ∀ i, IsEncodingOf (β i) (x i) (M i)) :
    Poly Γ fun i => periodRelativePlaneRecode (n := n i) (p i) (writeCells (A i)) (writeCells (B i)) (x i) := by
  classical
  let input i := periodRelativePlaneInput (n := n i) (p i) (writeCells (A i)) (writeCells (B i)) (x i)
  have hInput : Poly Γ input := periodRelativePlaneInput_poly hp hn hm hlo hup hx
  have dBound (i : Γ.ι) : (input i).1 ≤ m i := by
    unfold input periodRelativePlaneInput
    let S : Finset (Fin (m i)) := periodRelativeSelection (periodRelativeBlocks
      (periodMultiplicationTable (p i) (readPeriodCells (m i) (writeCells (B i))))
      (periodInclusionMatrix (p i) (readPeriodCells (n i) (writeCells (A i)))
        (readPeriodCells (m i) (writeCells (B i)))))
    have c := Finset.card_le_univ S
    rw [Fintype.card_fin] at c
    exact c
  have d : PolyU Γ fun i => (input i).1 := PolyU.of_bd hInput.sigma_fst (hm.bd.of_le dBound)
  let δ i := 2*(input i).1
  have hδ : PolyU Γ δ := (Poly.un_const 2).un_mul d
  let T i := periodMultiplicationTable (p i) (readPeriodCells (n i) (writeCells (A i)))
  have hT : Poly Γ T := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hlo)
  have specific (i : Γ.ι) :
      (input i).2.2.1.FG ∧ ∀ j, Function.Injective
        (periodIdealPairing (T i) (periodPrefixIdealRows (input i).2.2.1 j)) := by
    let : Algebra (F i) (L i) := (IntermediateField.inclusion (incl i)).toRingHom.toAlgebra
    obtain ⟨b,hb,hX,hW⟩ := periodRelativePlaneInput_spec
      (hz i) (incl i) (hA i) (hB i) (sA i) (sB i) (x i) (M i) (enc i)
    let N := periodRelativeRestriction (periodRelativePlaneBasis b) (M i)
      ((x i).2.map (β i).equivFun.symm) (enc i).2.2
    have dEq : finrank (F i) (L i) = (input i).1 :=
      (finrank_eq_card_basis b).trans (Fintype.card_fin _)
    have rkN : N.rank = δ i := by
      rw [show N.rank = _ from periodRelativeRestriction_rank (periodRelativePlaneBasis b)
        (M i) _ (enc i).2.2, dEq, rank, Nat.mul_comm]
    have full : N.span = ⊤ := Submodule.eq_top_of_finrank_eq (rkN.trans (by
      rw [finrank_fintype_fun_eq_card, Fintype.card_fin]))
    have fg := N.finitelyGenerated
    have fgX := (Submodule.fg_map_iff _ (periodReadTableau_injective (α i) (Equiv.refl _))).1
      (hX.symm ▸ fg.restrictScalars)
    refine ⟨fgX, fun j => ?_⟩
    dsimp only [T]
    rw [readPeriodCells_write]
    exact periodIdealPairing_injective (hz i) (hA i) (sA i) _
      (periodPrefixIdeal_ne_zero_of_span N.carrierModule fg full j)
      (periodPrefixIdealRows_span (α i) hX fgX fg j)
  have data := periodModificationRecode_poly hn hδ hT hInput.sigma_snd.snd.snd
    hInput.sigma_snd.snd.fst (fun i => (specific i).1) (fun i => (specific i).2)
  exact Poly.sigma_mk (τ := fun i d => (Fin d → Fin (m i)) ×
    (Matrix (Fin (2*d)) (Fin (2*d)) (Fin (n i) → ℚ) × WrittenLattice (n i) (2*d)))
    d.toPoly (hInput.sigma_snd.fst.mk data)

end PrimeFiltration.OneField
