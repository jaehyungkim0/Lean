import PrimeFiltration.PeriodNormReindex

namespace PrimeFiltration.OneField
open QL Matrix NumberField
open scoped MatrixOrder

variable {F I J U V : Type} [Field F] [NumberField F]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype U] [Fintype V]

/-- Relabel the domain vectors and the entries of the output forms. -/
def reindexRoundingLift (lift : (I → F) →ₗ[F] Matrix U U F) (e : J ≃ I) (f : V ≃ U) :
    (J → F) →ₗ[F] Matrix V V F where
  toFun u := (lift (u ∘ e.symm)).submatrix f f
  map_add' u w := by change (lift ((u ∘ e.symm) + (w ∘ e.symm))).submatrix f f = _; rw [map_add]; rfl
  map_smul' a u := by change (lift (a • (u ∘ e.symm))).submatrix f f = _; rw [map_smul]; rfl

omit [NumberField F] [DecidableEq I] [DecidableEq J] [Fintype U] [Fintype V] in
private theorem liftAt_reindex (lift : (I → F) →ₗ[F] Matrix U U F)
    (e : J ≃ I) (f : V ≃ U) (v : Place F) (u : J → ℝ) :
    liftAt (reindexRoundingLift lift e f) v u = (liftAt lift v (u ∘ e.symm)).submatrix f f := by
  classical
  apply Matrix.ext
  intro a b
  simp only [liftAt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [e.symm_apply_apply]
  have single : (Pi.single j (1 : F)) ∘ e.symm = Pi.single (e j) 1 := by
    funext k
    simp only [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]
  simp only [Matrix.map_apply, reindexRoundingLift, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.submatrix_apply]
  rw [single]

omit [DecidableEq I] [DecidableEq J] in
private theorem supFun_image_reindex (e : J ≃ I) (Z : Finset (I → ℂ)) (u : J → ℝ) :
    supFun ((fun z : I → ℂ => z ∘ e) '' (Z : Set (I → ℂ))) u =
      supFun (Z : Set (I → ℂ)) (u ∘ e.symm) := by
  let c (z : I → ℂ) := z ∘ e
  have values (z : I → ℂ) : complexValue u (c z) = complexValue (u ∘ e.symm) z := by
    change (∑ j, (u j : ℂ) * z (e j)) = ∑ i, (u (e.symm i) : ℂ) * z i
    rw [← e.sum_comp]
    simp only [e.symm_apply_apply]
  apply le_antisymm
  · apply supFun_le (supFun_nonneg ..)
    rintro _ ⟨z,hz,rfl⟩
    rw [values]
    exact le_supFun Z.finite_toSet.isCompact _ hz
  · apply supFun_le (supFun_nonneg ..)
    intro z hz
    rw [← values]
    exact le_supFun (Z.finite_toSet.image c).isCompact _ ⟨z,hz,rfl⟩

omit [Fintype U] [Fintype V] in
/-- Renaming sampler and form coordinates preserves the norming-set
hypotheses, including the test-set cardinal bounds. -/
theorem reindexNLat_roundingData (S : NLat F I)
    (lift : (I → F) →ₗ[F] Matrix U U F) (A : Matrix U U F)
    (e : J ≃ I) (f : V ≃ U) {ε m : ℝ} (h : S.RoundingData lift A ε m) :
    (reindexNLat S e).RoundingData (reindexRoundingLift lift e f) (A.submatrix f f) ε m := by
  refine ⟨?_, fun u => (h.symm _).submatrix f, fun v => (h.pos v).submatrix f.injective,
    h.ε_pos, h.one_le, ?_⟩
  · intro u w hx
    have eq : lift (u ∘ e.symm) = lift (w ∘ e.symm) := by
      apply Matrix.ext
      intro a b
      have eq := congrFun₂ hx (f.symm a) (f.symm b)
      simp only [reindexRoundingLift, LinearMap.coe_mk, AddHom.coe_mk, submatrix_apply,
        f.apply_symm_apply] at eq
      exact eq
    have same := h.inj eq
    funext j
    simpa only [Function.comp_apply, e.symm_apply_apply] using congrFun same (e j)
  · intro v
    obtain ⟨Z, subset, bound, op⟩ := h.operator v
    let emb : (I → ℂ) ↪ (J → ℂ) := (Equiv.arrowCongr e.symm (Equiv.refl ℂ)).toEmbedding
    let Z' := Z.map emb
    have coe : (Z' : Set (J → ℂ)) = (fun z : I → ℂ => z ∘ e) '' (Z : Set (I → ℂ)) :=
      Finset.coe_map emb Z
    refine ⟨Z', ?_, by simpa [Z'] using bound, ?_⟩
    · rw [coe]
      exact Set.image_mono subset
    · intro u
      rw [liftAt_reindex, coe, supFun_image_reindex]
      exact ⟨Matrix.submatrix_mono (op (u ∘ e.symm)).1 f,
        Matrix.submatrix_mono (op (u ∘ e.symm)).2 f⟩

omit [Fintype U] [Fintype V] in
/-- A sound rounded result in the written coordinates remains rounded
in the intrinsic coordinates. -/
theorem reindexNLat_rounded (S : NLat F I)
    (lift : (I → F) →ₗ[F] Matrix U U F) (A : Matrix U U F)
    (e : J ≃ I) (f : V ≃ U) {ρ : ℚ} {c x : J → F}
    (h : (reindexNLat S e).Rounded (reindexRoundingLift lift e f) (A.submatrix f f) ρ c x) :
    S.Rounded lift A ρ (c ∘ e.symm) (x ∘ e.symm) := by
  refine ⟨?_, ?_⟩
  · apply mem_dualModule.2
    intro u hu
    have member : u ∘ e ∈ (reindexNLat S e).carrierModule := by
      change u ∘ e ∈ (S.toHermitianLattice.reindex e.symm).carrierModule
      apply (S.toHermitianLattice.mem_reindex).2
      simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using hu
    have eq : (x ∘ e.symm) ⬝ᵥ u = x ⬝ᵥ (u ∘ e) := by
      simp only [dotProduct, Function.comp_apply]
      rw [← e.sum_comp]
      simp only [e.symm_apply_apply]
    rw [eq]
    exact mem_dualModule.1 h.mem _ member
  · obtain ⟨lo,hi⟩ := h.le
    constructor
    · intro v
      apply (Matrix.submatrix_le_iff f).1
      exact lo v
    · intro v
      apply (Matrix.submatrix_le_iff f).1
      exact hi v

end PrimeFiltration.OneField
