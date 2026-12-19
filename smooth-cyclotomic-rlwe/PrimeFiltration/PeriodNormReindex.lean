import PrimeFiltration.PeriodLatticeRoundingSpec
import QL.Lattice.Hermitian.Constructions

namespace PrimeFiltration.OneField
open QL Matrix NumberField Module
open scoped MatrixOrder

variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]

set_option maxHeartbeats 700000 in
/-- Rename the coordinates of a normed lattice, including its norming sets. -/
noncomputable def reindexNLat (S : NLat F I) (e : J ≃ I) : NLat F J where
  toHermitianLattice := S.toHermitianLattice.reindex e.symm
  full := letI := S.full; inferInstance
  ideal j := S.ideal (e j)
  ne j := S.ne (e j)
  mod_eq := by
    ext u
    rw [HermitianLattice.mem_reindex, S.mod_eq, mem_directSumOfIdeals, mem_directSumOfIdeals]
    exact (e.forall_congr (fun j => by simp)).symm
  T := S.T.submatrix e e
  «over» v := congrArg (fun M => M.submatrix e e) (S.over v)
  P v := (fun u : I → ℂ => u ∘ e) '' S.P v
  compact v := (S.compact v).image (continuous_pi fun j => continuous_apply (e j))
  span v := by
    let E := LinearEquiv.funCongrLeft ℂ ℂ e
    change Submodule.span ℂ (E.toLinearMap '' S.P v) = ⊤
    rw [← Submodule.map_span, S.span, Submodule.map_top, LinearEquiv.range]
  conj v := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨star u, S.conj v u hu, ?_⟩
    funext j
    rfl
  unit v := by
    rintro _ ⟨u, hu, rfl⟩
    change hermitianProduct ((S.T.map v).submatrix e e) (u ∘ e) = 1
    exact (hermitianProduct_submatrix (S.T.map v) u e).trans (S.unit v u hu)

/-- Rename the coordinates of the integral form and comparison form. -/
def reindexMForm (a : MForm F I) (e : J ≃ I) : MForm F J :=
  ⟨a.φ.submatrix e e, a.G.submatrix e e, a.s⟩

omit [NumberField F] [DecidableEq I] [DecidableEq J] in
private theorem dotProduct_submatrix_comp (e : J ≃ I) (G : Matrix I I F)
    (u w : J → F) :
    u ⬝ᵥ G.submatrix e e *ᵥ w = (u ∘ e.symm) ⬝ᵥ G *ᵥ (w ∘ e.symm) := by
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [e.symm_apply_apply, ← e.sum_comp]
  simp only [e.symm_apply_apply]

set_option maxHeartbeats 700000 in
theorem reindexNLat_isMajorized (S : NLat F I) (e : J ≃ I) (a : MForm F I)
    (ha : S.IsMajorized a) : (reindexNLat S e).IsMajorized (reindexMForm a e) := by
  refine ⟨⟨fun v => (ha.pos v).submatrix e.injective, ha.s_pos, ?_, ?_⟩,
    { val := ?_, pos := fun v _ _ hx => ((ha.integral.totPos v).submatrix e.injective).dotProduct_mulVec_pos hx
      symm := .ext fun i j => ha.integral.symm.apply (i := e i) (j := e j) }⟩
  · intro v
    change (((a.G.map v).reindex e.symm e.symm)⁻¹ * (a.φ.map v).reindex e.symm e.symm).trace ≤ 1
    rw [inv_reindex]
    change (((a.G.map v)⁻¹).submatrix e e * (a.φ.map v).submatrix e e).trace ≤ 1
    rw [submatrix_mul_equiv]
    exact (e.sum_comp (fun i => (((a.G.map v)⁻¹ * a.φ.map v) i i))).trans_le (ha.trace_le v)
  · intro v
    apply supForm_le (by exact_mod_cast ha.s_pos.le)
    rintro _ ⟨u, hu, rfl⟩
    change hermitianProduct ((a.G.map v).submatrix e e) (u ∘ e) ≤ a.s
    exact (hermitianProduct_submatrix (a.G.map v) u e).trans_le (ha.herm_le hu)
  · intro u hu w hw
    change IsIntegral ℤ (u ⬝ᵥ a.φ.submatrix e e *ᵥ w)
    rw [dotProduct_submatrix_comp]
    exact ha.integral.val _ ((HermitianLattice.mem_reindex S.toHermitianLattice).1 hu) _ ((HermitianLattice.mem_reindex S.toHermitianLattice).1 hw)

end PrimeFiltration.OneField
