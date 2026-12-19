import PrimeFiltration.PrimePowerRelativeTraceWritten

namespace PrimeFiltration

open QL QL.P01 Matrix Module NumberField OneField

/-- Restrict a written plane using the multiplication tables of the two
fields and their written inclusion matrix. -/
noncomputable def primePowerRelativePlaneInput {n m : ℕ} [NeZero n] [NeZero m]
    (T : Fin m → Fin m → Fin m → ℚ) (U : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin m) (Fin n) ℚ) (x : WrittenLattice m 2) :
    Σ d : ℕ, (Fin d → Fin m) ×
      (Submodule ℤ (Fin (2*d) → Fin n → ℚ) × Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ)) :=
  let rows := periodRelativeBlocks T E
  let S := periodRelativeSelection rows
  let ids := periodSelectedIndices S
  let P := periodRelativeFrameInv rows ids
  ⟨S.card, ids, periodRelativePlaneGroup P x, periodRelativePlaneGram T E (primePowerSharpRows U) ids x.2⟩

theorem primePowerRelativePlaneInput_poly {Γ : Ctx} {n m : Γ.ι → ℕ}
    [∀ i, NeZero (n i)] [∀ i, NeZero (m i)]
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {U : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ} {x : ∀ i, WrittenLattice (m i) 2}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hT : Poly Γ T) (hU : Poly Γ U) (hE : Poly Γ E)
    (hx : Poly Γ x) : Poly Γ fun i => primePowerRelativePlaneInput (T i) (U i) (E i) (x i) := by
  have dual := primePowerSharpRows_poly hn hU
  have rows := periodRelativeBlocks_poly hn hm hT hE
  have sel := periodRelativeSelection_poly hn hm rows
  have id := periodSelectedIndices_poly hm sel
  have d := sel.finset_card
  have P := periodRelativeFrameInv_poly hn hm d rows id
  have W := periodRelativePlaneGroup_poly d hn hm P hx
  have G := periodRelativePlaneGram_poly hn hm d hT hE dual id hx.snd
  exact Poly.sigma_mk (τ := fun i d => (Fin d → Fin (m i)) ×
    (Submodule ℤ (Fin (2*d) → Fin (n i) → ℚ) × Matrix (Fin (2*d)) (Fin (2*d)) (Fin (n i) → ℚ)))
    d.toPoly (id.mk (W.mk G))

theorem primePowerRelativeBlocks_spec {n m : ℕ}
    {K : Type} [Field K] [NumberField K] {F L : IntermediateField ℚ K}
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L} (h : F ≤ L)
    {T : Fin m → Fin m → Fin m → ℚ} {E : Matrix (Fin m) (Fin n) ℚ}
    (hT : IsMultiplicationTable β T)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion h (α j)) i)
    (j : Fin m) (a : Fin n) :
    β.equivFun.symm (periodRelativeBlocks T E (finProdFinEquiv (j,a))) =
      IntermediateField.inclusion h (α a) * β j := by
  have col : E.col a = β.equivFun (IntermediateField.inclusion h (α a)) :=
    funext fun i => hE i a
  have unit : Pi.single j (1 : ℚ) = β.equivFun (β j) := by
    funext i
    simp only [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply]
    by_cases eq : j = i <;> simp [eq]
  unfold periodRelativeBlocks
  rw [Equiv.symm_apply_apply, col, unit, decode_periodProduct_of_table hT,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, mul_comm]

/-- The computed child input carries the actual restricted integer
module and the relative-trace metric in the selected relative basis. -/
theorem primePowerRelativePlaneInput_spec {n m : ℕ} [NeZero n] [NeZero m]
    {K : Type} [Field K] [NumberField K] {F L : IntermediateField ℚ K}
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L} (h : F ≤ L)
    {T : Fin m → Fin m → Fin m → ℚ} {U : Fin n → Fin n → Fin n → ℚ}
    {E : Matrix (Fin m) (Fin n) ℚ}
    (hT : IsMultiplicationTable β T) (hU : IsMultiplicationTable α U)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion h (α j)) i)
    (x : WrittenLattice m 2) (M : HermitianLattice L (Fin 2)) (hx : IsEncodingOf β x M) :
    letI : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let out := primePowerRelativePlaneInput T U E x
    ∃ b : Basis (Fin out.1) F L,
      (∀ i, b i = β (out.2.1 i)) ∧
      (out.2.2.1.map (periodReadTableau α (Equiv.refl (Fin (2*out.1)))) =
        (resMod (periodRelativePlaneBasis b) M.carrierModule).restrictScalars ℤ) ∧
      out.2.2.2.map α.equivFun.symm =
        periodRelativeTraceGram (periodRelativePlaneBasis b) (x.2.map β.equivFun.symm) := by
  intro out
  let : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion h)
  let rows := periodRelativeBlocks T E
  let S := periodRelativeSelection rows
  let ids := periodSelectedIndices S
  change ∃ b : Basis (Fin S.card) F L, (∀ i, b i = β (ids i)) ∧
    ((periodRelativePlaneGroup (periodRelativeFrameInv rows ids) x).map
      (periodReadTableau α (Equiv.refl (Fin (2*S.card)))) =
      (resMod (periodRelativePlaneBasis b) M.carrierModule).restrictScalars ℤ) ∧
    (periodRelativePlaneGram T E (primePowerSharpRows U) ids x.2).map α.equivFun.symm =
      periodRelativeTraceGram (periodRelativePlaneBasis b) (x.2.map β.equivFun.symm)
  have rowSpec (j : Fin m) (a : Fin n) :
      β.equivFun.symm (rows (finProdFinEquiv (j,a))) = algebraMap F L (α a) * β j :=
    primePowerRelativeBlocks_spec h hT hE j a
  obtain ⟨b, hb⟩ := periodSelectedIndices_basis β S (periodRelativeSelection_eq α β rows rowSpec)
  exact ⟨b, hb, periodRelativePlaneGroup_spec α β b rows ids hb
    (fun j a => (rowSpec j a).trans (Algebra.smul_def (α a) (β j)).symm) x M hx,
    primePowerRelativePlaneGram_spec hT hU hE ids x.2 b hb⟩

end PrimeFiltration
