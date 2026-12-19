import PrimeFiltration.PeriodPseudoBasisSplit
import Mathlib.LinearAlgebra.Matrix.Block

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] {δ : ℕ}
    {Y : Submodule (𝓞 F) (Fin δ → F)}

/-- Unit pivots in each inverse prefix produce a pseudo-basis of the
entire module. -/
theorem periodPrefix_isPseudoBasis (fg : Y.FG) (nz : ∀ i, periodPrefixIdeal Y i ≠ 0)
    (v : Fin δ → Fin δ → F)
    (hv : ∀ i, v i ∈ (↑((periodPrefixIdeal Y i)⁻¹) : Submodule (𝓞 F) F) • periodPrefix Y (i.val+1))
    (one : ∀ i, v i i = 1) :
    IsPseudoBasis Y (periodPrefixIdeal Y) v := by
  classical
  have zeros {i j : Fin δ} (h : i < j) : v i j = 0 := by
    have h' : i.val + 1 ≤ j.val := h
    refine Submodule.smul_induction_on (p := fun z : Fin δ → F => z j = 0) (hv i)
      (fun a _ x hx => ?_) fun x y hx hy => ?_
    · simp [Pi.smul_apply, (periodPrefix_mem.1 hx).2 j h']
    · simp [Pi.add_apply, hx, hy]
  have tri : (Matrix.of v).IsLowerTriangular := fun _ _ lt => zeros lt
  have det : (Matrix.of v).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ tri]
    simpa only [Matrix.of_apply, one, Finset.prod_const_one] using (one_ne_zero : (1 : F) ≠ 0)
  refine ⟨nz, Matrix.linearIndependent_rows_of_det_ne_zero det, ?_⟩
  let L i := idealLine (periodPrefixIdeal Y i) (v i)
  have split (i : Fin δ) : periodPrefix Y (i.val+1) = periodPrefix Y i.val ⊔ L i :=
    periodPrefix_split fg (hv i) (one i)
  have total : ∀ k, k ≤ δ → periodPrefix Y k ≤ ⨆ i, L i := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      have e : x = 0 := funext fun j => (periodPrefix_mem.1 hx).2 j (Nat.zero_le _)
      rw [e]
      exact Submodule.zero_mem _
    | succ k ih =>
      intro le
      let i : Fin δ := ⟨k, by omega⟩
      change periodPrefix Y (i.val+1) ≤ _
      rw [split i]
      exact sup_le (ih (by omega)) (le_iSup L i)
  change Y = ⨆ i, L i
  refine le_antisymm ?_ (iSup_le fun i => ?_)
  · apply le_trans (b := periodPrefix Y δ) _ (total δ le_rfl)
    intro x hx
    exact periodPrefix_mem.2 ⟨hx, fun j h => (j.isLt.not_ge h).elim⟩
  · exact (le_sup_right.trans (split i).ge).trans inf_le_left

end PrimeFiltration.OneField
