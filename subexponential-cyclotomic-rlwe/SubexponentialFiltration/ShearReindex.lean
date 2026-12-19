import SubexponentialFiltration.QuadricShear
import PrimeFiltration.PeriodImprovementReindex

namespace SubexponentialFiltration

open QL QL.Descent Matrix Module NumberField PrimeFiltration OneField

variable {F I J : Type} [Field F] [NumberField F] [IsTotallyReal F]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [IsTotallyReal F] in
/-- Reindex the functional along with the tensor coordinates. -/
theorem dual_reindex (M : NLat F I) (e : J ≃ I) {χ : I → F}
    (mem : χ ∈ dualModule M.carrierModule) : χ ∘ e ∈ dualModule (reindexNLat M e).carrierModule := by
  intro x hx
  have row : x ∘ e.symm ∈ M.carrierModule := (HermitianLattice.mem_reindex M.toHermitianLattice).1 hx
  have h := mem _ row
  change IsIntegral ℤ ((χ ∘ e) ⬝ᵥ x)
  rw [show x = (x ∘ e.symm) ∘ e by simp [Function.comp_assoc], periodDot_reindex]
  exact h

set_option maxHeartbeats 1100000 in
/-- The exclusion of positive-degree lines survives a permutation of the
written tensor coordinates, with its metric transported by the same map. -/
theorem noLine_reindex (M : NLat F I) (e : J ≃ I)
    {K : Matrix I I F} (pos : TotPos K)
    (noLine : ∀ W : M.Saturated, moduleRank W.1 = 1 → (Metric.ofE _ pos).degree W.1 ≤ 0)
    (W : (reindexNLat M e).Saturated) (rk : moduleRank W.1 = 1) :
    (Metric.ofE (K.submatrix e e) (fun v => (pos v).submatrix e.injective)).degree W.1 ≤ 0 := by
  let M' := reindexNLat M e
  let A := (1 : Matrix J J F).submatrix e.symm id
  let iso := LinearEquiv.funCongrLeft F F e.symm
  let W' := M.saturatedCut (W.span.map iso.toLinearMap)
  have hA (y : J → F) : A *ᵥ y = y ∘ e.symm := submatrix_one_mulVec _ _
  have injective : Function.Injective A.mulVec := by
    intro x y he
    change A *ᵥ x = A *ᵥ y at he
    rw [hA, hA] at he
    exact e.symm.surjective.injective_comp_right he
  have read (y : J → F) : y ∈ M'.carrierModule ↔ A *ᵥ y ∈ M.carrierModule := by
    rw [hA]
    exact HermitianLattice.mem_reindex M.toHermitianLattice
  have eq : W'.1 = imageUnder A W.1 := by
    apply Submodule.ext
    intro v
    rw [mem_imageUnder]
    constructor
    · rintro ⟨vmem, vv⟩
      obtain ⟨y, ys, yy⟩ := vv
      change y ∘ e.symm = v at yy
      have ye : A *ᵥ y = v := (hA y).trans yy
      have ym : y ∈ M'.carrierModule := (read y).2 (ye ▸ vmem)
      refine ⟨y, ?_, ye⟩
      change y ∈ W.1
      have h : y ∈ (M'.saturatedCut W.span).1 := ⟨ym,ys⟩
      rwa [W.saturatedCut_span] at h
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(read y).1 (W.2.le hy), ⟨y, Submodule.subset_span hy, ?_⟩⟩
      exact (hA y).symm
  have rk' : moduleRank W'.1 = 1 := eq ▸ (rk_imageUnder (fun y _ h => injective (h.trans (mulVec_zero A).symm))).trans rk
  let h := Metric.ofE (K.submatrix e e) (fun v => (pos v).submatrix e.injective)
  let h' := Metric.ofE K pos
  have deg := h.deg_imageUnder_of_isometry (M'.fg_of_le W.2.le) h' (A := A)
    (fun v y _ => by
      change (Metric.ofE K pos).squaredNormAt v (A *ᵥ y) =
        (Metric.ofE (K.submatrix e e) (fun v => (pos v).submatrix e.injective)).squaredNormAt v y
      rw [(Metric.over_ofE K pos).squaredNormAt_eq, hA,
        (Metric.over_ofE (K.submatrix e e) (fun v => (pos v).submatrix e.injective)).squaredNormAt_eq]
      rw [← periodDot_reindex e (y ∘ e.symm), ← periodMatrixVector_reindex e,
        Function.comp_assoc, e.symm_comp_self, Function.comp_id])
  rw [← eq] at deg
  exact deg ▸ noLine W' rk'

end SubexponentialFiltration
