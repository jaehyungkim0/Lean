import PrimeFiltration.PrimePowerRelativePlaneInput
import PrimeFiltration.TableFullGroupRecode

namespace PrimeFiltration

open QL QL.P01 OneField Matrix Module NumberField

/-- Recode the restricted plane and keep the frame used to return
the child answer to the upper field. -/
noncomputable def smoothRelativePlaneRecode {n m : ℕ} [NeZero n] [NeZero m]
    (T : Fin m → Fin m → Fin m → ℚ) (U : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin m) (Fin n) ℚ) (one : Fin n → ℚ) (x : WrittenLattice m 2) :
    Σ d : ℕ, (Fin d → Fin m) ×
      (Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ) × WrittenLattice n (2*d)) :=
  let out := primePowerRelativePlaneInput T U E x
  ⟨out.1, out.2.1, tableModificationRecode U one out.2.2.2 out.2.2.1⟩

set_option maxHeartbeats 3000000 in
theorem smoothRelativePlaneRecode_spec {n m : ℕ} [NeZero n] [NeZero m]
    {K : Type} [Field K] [NumberField K] {F L : IntermediateField ℚ K} [IsTotallyReal L]
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L} (h : F ≤ L)
    {T : Fin m → Fin m → Fin m → ℚ} {U : Fin n → Fin n → Fin n → ℚ}
    {E : Matrix (Fin m) (Fin n) ℚ}
    (hT : IsMultiplicationTable β T) (hU : IsMultiplicationTable α U)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion h (α j)) i)
    (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = α i)
    (one : Fin n → ℚ) (hOne : α.equivFun.symm one = 1)
    (x : WrittenLattice m 2) (M : HermitianLattice L (Fin 2)) (rank : M.rank = 2)
    (hx : IsEncodingOf β x M) :
    letI : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let out := smoothRelativePlaneRecode T U E one x
    let G := x.2.map β.equivFun.symm
    let R := out.2.2.1.map α.equivFun.symm
    ∃ b : Basis (Fin out.1) F L, (∀ i, b i = β (out.2.1 i)) ∧
      ∃ (inj : Function.Injective R.mulVec) (V : LatData F (Fin (2*out.1))),
        V.lat = (periodRelativeRestriction (periodRelativePlaneBasis b) M G hx.2.2).pull R inj ∧
        IsEncodingOf α out.2.2.2 V.lat := by
  intro out G R
  let : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion h)
  let input := primePowerRelativePlaneInput T U E x
  obtain ⟨b, hb, hX, hW⟩ := primePowerRelativePlaneInput_spec h hT hU hE x M hx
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
  obtain ⟨hR, V, hV, enc⟩ := tableFullGroupRecode_spec hU B₀ hB₀ one hOne N _ Gram _ hX
  exact ⟨b, hb, hR, V, hV, enc⟩

set_option maxHeartbeats 3000000 in
theorem smoothRelativePlaneRecode_poly {Γ : Ctx} {n m : Γ.ι → ℕ}
    [∀ i, NeZero (n i)] [∀ i, NeZero (m i)]
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {U : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {F L : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (L i)]
    {α : ∀ i, Basis (Fin (n i)) ℚ (F i)} {β : ∀ i, Basis (Fin (m i)) ℚ (L i)}
    {x : ∀ i, WrittenLattice (m i) 2} {M : ∀ i, HermitianLattice (L i) (Fin 2)}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hT : Poly Γ T) (hU : Poly Γ U) (hE : Poly Γ E)
    (hOne : Poly Γ one) (hx : Poly Γ x) (incl : ∀ i, F i ≤ L i)
    (correctT : ∀ i, IsMultiplicationTable (β i) (T i))
    (correctU : ∀ i, IsMultiplicationTable (α i) (U i))
    (correctE : ∀ i j k, E i j k = (β i).repr (IntermediateField.inclusion (incl i) (α i k)) j)
    (rank : ∀ i, (M i).rank = 2) (enc : ∀ i, IsEncodingOf (β i) (x i) (M i)) :
    Poly Γ fun i => smoothRelativePlaneRecode (T i) (U i) (E i) (one i) (x i) := by
  classical
  let input i := primePowerRelativePlaneInput (T i) (U i) (E i) (x i)
  have hInput : Poly Γ input := primePowerRelativePlaneInput_poly hn hm hT hU hE hx
  have dBound (i : Γ.ι) : (input i).1 ≤ m i :=
    (Finset.card_le_univ (periodRelativeSelection (periodRelativeBlocks (T i) (E i)))).trans_eq
      (Fintype.card_fin _)
  have d : PolyU Γ fun i => (input i).1 := PolyU.of_bd hInput.sigma_fst (hm.bd.of_le dBound)
  let δ i := 2*(input i).1
  have hδ : PolyU Γ δ := (Poly.un_const 2).un_mul d
  have specific (i : Γ.ι) :
      (input i).2.2.1.FG ∧ ∀ j, Function.Injective
        (periodIdealPairing (U i) (periodPrefixIdealRows (input i).2.2.1 j)) := by
    let : Algebra (F i) (L i) := (IntermediateField.inclusion (incl i)).toRingHom.toAlgebra
    obtain ⟨b,hb,hX,hW⟩ := primePowerRelativePlaneInput_spec
      (incl i) (correctT i) (correctU i) (correctE i) (x i) (M i) (enc i)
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
    exact periodIdealPairing_injective_of_table (correctU i) _
      (periodPrefixIdeal_ne_zero_of_span N.carrierModule fg full j)
      (periodPrefixIdealRows_span (α i) hX fgX fg j)
  have data := tableModificationRecode_poly hn hδ hU hOne hInput.sigma_snd.snd.snd
    hInput.sigma_snd.snd.fst (fun i => (specific i).1) (fun i => (specific i).2)
  exact Poly.sigma_mk (τ := fun i d => (Fin d → Fin (m i)) ×
    (Matrix (Fin (2*d)) (Fin (2*d)) (Fin (n i) → ℚ) × WrittenLattice (n i) (2*d)))
    d.toPoly (hInput.sigma_snd.fst.mk data)

end PrimeFiltration
