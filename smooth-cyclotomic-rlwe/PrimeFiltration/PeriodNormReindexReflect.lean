import PrimeFiltration.PeriodNormReindex

namespace PrimeFiltration.OneField

open QL Matrix NumberField
open scoped MatrixOrder

variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]

set_option maxHeartbeats 1200000 in
theorem reindexNLat_isMajorized_reflect (S : NLat F I) (e : J ≃ I) (a : MForm F I)
    (h : (reindexNLat S e).IsMajorized (reindexMForm a e)) : S.IsMajorized a := by
  have sub (B : Matrix I I ℝ) : (B.submatrix e e).submatrix e.symm e.symm = B := by
    ext i j
    simp
  have dot (B : Matrix I I F) (u w : I → F) :
      (u ∘ e) ⬝ᵥ B.submatrix e e *ᵥ (w ∘ e) = u ⬝ᵥ B *ᵥ w := by
    simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
    have inner (j : J) := e.sum_comp (fun i => B (e j) i * w i)
    simp only [inner]
    exact e.sum_comp (fun i => u i * ∑ j, B i j * w j)
  have pos (v : Place F) : (a.G.map v).PosDef := by
    have p : ((a.G.map v).submatrix e e).PosDef := h.pos v
    exact (sub (a.G.map v)) ▸ p.submatrix e.symm.injective
  have φpos (v : Place F) : (a.φ.map v).PosDef := by
    have p : ((a.φ.map v).submatrix e e).PosDef := h.integral.totPos v
    exact (sub (a.φ.map v)) ▸ p.submatrix e.symm.injective
  refine ⟨⟨pos,h.s_pos,?_,?_⟩,?_⟩
  · intro v
    have h' := h.trace_le v
    change (((a.G.map v).reindex e.symm e.symm)⁻¹ * (a.φ.map v).reindex e.symm e.symm).trace ≤ 1 at h'
    rw [inv_reindex] at h'
    change (((a.G.map v)⁻¹).submatrix e e * (a.φ.map v).submatrix e e).trace ≤ 1 at h'
    rw [submatrix_mul_equiv] at h'
    exact (e.sum_comp (fun i => (((a.G.map v)⁻¹ * a.φ.map v) i i))).symm.trans_le h'
  · intro v
    apply supForm_le (by exact_mod_cast h.s_pos.le)
    intro u hu
    have member : u ∘ e ∈ (reindexNLat S e).P v := ⟨u,hu,rfl⟩
    exact (hermitianProduct_submatrix (a.G.map v) u e).symm.trans_le (h.herm_le member)
  · refine { val := ?_, pos := fun v _ _ hx => (φpos v).dotProduct_mulVec_pos hx,
             symm := .ext fun i j => ?_ }
    · have hh := h.integral.symm.apply (i := e.symm i) (j := e.symm j)
      change a.φ (e (e.symm j)) (e (e.symm i)) = a.φ (e (e.symm i)) (e (e.symm j)) at hh
      simpa only [Equiv.apply_symm_apply] using hh
    · intro u hu w hw
      have member (z : I → F) (hz : z ∈ S.toHermitianLattice.carrierModule) :
          z ∘ e ∈ (reindexNLat S e).toHermitianLattice.carrierModule := by
        apply (HermitianLattice.mem_reindex S.toHermitianLattice).2
        convert hz using 1
        funext i
        exact congrArg z (e.apply_symm_apply i)
      exact dot _ u w ▸ h.integral.val _ (member u hu) _ (member w hw)

end PrimeFiltration.OneField
