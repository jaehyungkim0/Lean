import PrimeFiltration.SmoothTotientHermitianReadout

namespace PrimeFiltration

open QL Module NumberField Matrix

/-- The carrier of the real block lattice is full if the Hermitian input is full. -/
theorem cmRealLattice_full {L ι : Type} [Field L] [NumberField L] [IsCMField L] [Fintype ι]
    {u : L} (hu : u^2 = -1) (U : HermitianLattice L ι ℂ) [U.Full]
    (G : Matrix ι ι L) (metricOver : ∀ w, U.metric.gram w = G.map w) :
    (cmRealLattice hu U G metricOver).Full := by
  classical
  apply HermitianLattice.Full.mk
  apply Submodule.eq_top_of_finrank_eq
  change moduleRank (cmRealModule hu U.carrierModule) = finrank (maximalRealSubfield L) (ι ⊕ ι → maximalRealSubfield L)
  rw [(cmRealLattice_rank_degree hu U G metricOver _ U.finitelyGenerated).1, show moduleRank U.carrierModule = _ from U.rk_eq_card,
    finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]

/-- Flattening the two blocks to a single index type preserves the carrier
and the entire degree function. -/
theorem blockReindexDegree {F ι κ : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : HermitianLattice F ι) (e : ι ≃ κ) :
    ∃ iso : Degree.Iso M.degree (M.reindex e).degree,
      ∀ W x, x ∈ (iso W).val ↔ x ∘ e ∈ W.val := by
  let A := (1 : Matrix ι ι F).submatrix e.symm id
  obtain ⟨iso, image⟩ := M.exists_iso_of_isometry (A := A) (M.imageUnder_reindex e) (by
    intro v x hx
    rw [show A *ᵥ x = x ∘ e.symm from submatrix_one_mulVec e.symm x]
    let y := atPlace v x
    change (y ∘ e.symm) ⬝ᵥ (((M.metric.gram v).submatrix e.symm e.symm) *ᵥ (y ∘ e.symm)) =
      y ⬝ᵥ (M.metric.gram v *ᵥ y)
    simp only [submatrix_mulVec_equiv, comp_equiv_dotProduct_comp_equiv, Equiv.symm_symm,
      Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id])
  refine ⟨iso, fun W x => ?_⟩
  rw [image, mem_imageUnder]
  change (∃ y ∈ W.val, A *ᵥ y = x) ↔ _
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [show A *ᵥ y = y ∘ e.symm from submatrix_one_mulVec e.symm y]
    simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hy
  · intro hx
    exact ⟨x ∘ e,hx,by
      rw [show A *ᵥ (x ∘ e) = (x ∘ e) ∘ e.symm from submatrix_one_mulVec e.symm _]
      simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩

/-- A basis of the integer carrier has the same coordinates after the
lattice indices are renamed. -/
noncomputable def blockReindexBasis {F ι κ : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : HermitianLattice F ι) (e : ι ≃ κ) {k : ℕ}
    (b : Basis (Fin k) ℤ (M.carrierModule.restrictScalars ℤ)) :
    Basis (Fin k) ℤ ((M.reindex e).carrierModule.restrictScalars ℤ) :=
  b.map (((LinearEquiv.funCongrLeft (𝓞 F) F e.symm).submoduleMap M.carrierModule).restrictScalars ℤ)

theorem blockReindexBasis_apply {F ι κ : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : HermitianLattice F ι) (e : ι ≃ κ) {k : ℕ}
    (b : Basis (Fin k) ℤ (M.carrierModule.restrictScalars ℤ)) (j : Fin k) :
    (blockReindexBasis M e b j).val = (b j).val ∘ e.symm := by
  let f := ((LinearEquiv.funCongrLeft (𝓞 F) F e.symm).submoduleMap M.carrierModule).restrictScalars ℤ
  have eq : blockReindexBasis M e b j = f (b j) := Basis.map_apply b f j
  rw [eq]
  rfl

theorem blockReindexBasis_read {F ι κ : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : HermitianLattice F ι) (e : ι ≃ κ) {k : ℕ}
    (b : Basis (Fin k) ℤ (M.carrierModule.restrictScalars ℤ)) (z : Fin k → ℤ) :
    ((blockReindexBasis M e b).equivFun.symm z).val = (b.equivFun.symm z).val ∘ e.symm := by
  simp only [Basis.equivFun_symm_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower, blockReindexBasis_apply]
  funext i
  simp [Finset.sum_apply]

set_option maxHeartbeats 900000 in
/-- An ordered exhaustive chain in flattened coordinates is an ordered
exhaustive chain in the block lattice with the same integer output. -/
theorem blockReindexChain {F ι κ : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : HermitianLattice F ι) (e : ι ≃ κ) {k : ℕ}
    (b : Basis (Fin k) ℤ (M.carrierModule.restrictScalars ℤ))
    (out : List (List (Fin k → ℤ)))
    (chain : List {W : (M.reindex e).Saturated // (M.reindex e).IsTerm W}) :
    chain.Pairwise (· < ·) → (∀ W, W ∈ chain) →
    List.Forall₂ (fun rows (W : {V : (M.reindex e).Saturated // (M.reindex e).IsTerm V}) => ∀ z,
      z ∈ Submodule.span ℤ {t | t ∈ rows} ↔ ((blockReindexBasis M e b).equivFun.symm z).val ∈ W.val.val) out chain →
    ∃ unflat : List {W : M.Saturated // M.IsTerm W},
      unflat.Pairwise (· < ·) ∧ (∀ W, W ∈ unflat) ∧
      List.Forall₂ (fun rows (W : {V : M.Saturated // M.IsTerm V}) => ∀ z,
        z ∈ Submodule.span ℤ {t | t ∈ rows} ↔ (b.equivFun.symm z).val ∈ W.val.val) out unflat := by
  classical
  intro sorted complete cert
  obtain ⟨iso, image⟩ := blockReindexDegree M e
  have terms (Y : M.Saturated) : M.IsTerm Y ↔ (M.reindex e).IsTerm (iso Y) := by
    change M.degree.IsTerm Y ↔ (M.reindex e).degree.IsTerm (iso Y)
    rw [Degree.isTerm_iff_lt, Degree.isTerm_iff_lt, iso.muMaxOn_eq, iso.muMinOn_eq, iso.map_bot, iso.map_top]
  have onto (W : (M.reindex e).Saturated) : ∃ Y : M.Saturated, iso Y = W := iso.exists_eq bot_le le_top
  let unflatten (W : {V : (M.reindex e).Saturated // (M.reindex e).IsTerm V}) :
      {V : M.Saturated // M.IsTerm V} :=
    ⟨(onto W.val).choose, (terms _).mpr ((onto W.val).choose_spec.symm ▸ W.property)⟩
  have eq (W) : iso (unflatten W).val = W.val := (onto W.val).choose_spec
  refine ⟨chain.map unflatten, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    apply sorted.imp
    intro W Z lt
    change (unflatten W).val < (unflatten Z).val
    apply iso.lt_iff_lt.mp
    rwa [eq,eq]
  · intro Y
    let Z : {V : (M.reindex e).Saturated // (M.reindex e).IsTerm V} :=
      ⟨iso Y.val,(terms _).mp Y.property⟩
    exact List.mem_map.mpr ⟨Z,complete Z,Subtype.ext (iso.toEmb.injective (eq Z))⟩
  · apply List.forall₂_map_right_iff.mpr
    apply cert.imp
    intro rows W h z
    refine (h z).trans ?_
    rw [blockReindexBasis_read, ← eq W, image]
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

end PrimeFiltration
