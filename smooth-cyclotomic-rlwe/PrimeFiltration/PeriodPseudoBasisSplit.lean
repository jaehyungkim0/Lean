import PrimeFiltration.PeriodPseudoBasisPrefix
import QL.Algo.Field.Order.Products
import QL.Lattice.Hermitian.Module.Line

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] {δ : ℕ}
    {Y : Submodule (𝓞 F) (Fin δ → F)} {i : Fin δ}

/-- Multiplying a prefix by the inverse of its projected ideal makes the
projection contain one. -/
theorem periodPrefixInverse_one (fg : Y.FG) (nz : periodPrefixIdeal Y i ≠ 0) :
    (1 : F) ∈ ((((periodPrefixIdeal Y i)⁻¹ : FractionalIdealOf F) : Submodule (𝓞 F) F) •
      periodPrefix Y (i.val+1)).map (LinearMap.proj i) := by
  let I := periodPrefixIdeal Y i
  let W := periodPrefix Y (i.val+1)
  let V := (↑(I⁻¹) : Submodule (𝓞 F) F) • W
  change (1 : F) ∈ V.map (LinearMap.proj i)
  have one : (1 : F) ∈ I⁻¹ * I := inv_mul_cancel₀ nz ▸ FractionalIdeal.one_mem_one _
  refine FractionalIdeal.mul_induction_on (C := fun t => t ∈ V.map (LinearMap.proj i)) one (fun a ha b hb => ?_) fun _ _ => Submodule.add_mem _
  obtain ⟨x,hx,ex⟩ := Submodule.mem_map.1 (show b ∈ W.map (LinearMap.proj i) from periodPrefixIdeal_eq fg i ▸ hb)
  exact ⟨a • x, Submodule.smul_mem_smul ha hx, by change a * x i = a * b; exact congrArg (a * ·) ex⟩

/-- A lift from the inverse multiple splits one coordinate of the module. -/
theorem periodPrefix_split (fg : Y.FG) {v : Fin δ → F}
    (hv : v ∈ (↑((periodPrefixIdeal Y i)⁻¹) : Submodule (𝓞 F) F) • periodPrefix Y (i.val+1))
    (one : v i = 1) :
    periodPrefix Y (i.val+1) = periodPrefix Y i.val ⊔ idealLine (periodPrefixIdeal Y i) v := by
  have line : idealLine (periodPrefixIdeal Y i) v ≤ periodPrefix Y (i.val+1) := by
    rintro _ ⟨b,hb,rfl⟩
    refine Submodule.smul_induction_on (p := fun x => b • x ∈ periodPrefix Y (i.val+1)) hv
      (fun a ha x hx => ?_) (fun x y hx hy => ?_)
    · have hab : b * a ∈ (1 : FractionalIdealOf F) :=
        (mul_inv_le_one : periodPrefixIdeal Y i * (periodPrefixIdeal Y i)⁻¹ ≤ 1)
          (FractionalIdeal.mul_mem_mul hb (show a ∈ (periodPrefixIdeal Y i)⁻¹ from ha))
      rw [smul_smul]
      exact (idealSmul_one _).le (smul_mem_idealSmul hab hx)
    · rw [smul_add]
      exact Submodule.add_mem _ hx hy
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) line)
  · have xi : x i ∈ periodPrefixIdeal Y i := by
      change x i ∈ (periodPrefixIdeal Y i : Submodule (𝓞 F) F)
      rw [periodPrefixIdeal_eq fg]
      exact ⟨x,hx,rfl⟩
    have hvx := smul_mem_idealLine xi v
    have hsub := periodPrefix_mem.1 (Submodule.sub_mem _ hx (line hvx))
    have he : x - x i • v ∈ periodPrefix Y i.val := periodPrefix_mem.2 ⟨hsub.1, fun j hj => by
      by_cases eq : j = i
      · subst j
        simp [Pi.smul_apply, one]
      · exact hsub.2 j (by have := Fin.val_injective.ne eq; omega)⟩
    simpa only [sub_add_cancel] using (Submodule.add_mem_sup he hvx)
  · exact periodPrefix_mem.2 ⟨(periodPrefix_mem.1 hx).1, fun j hj =>
      (periodPrefix_mem.1 hx).2 j (i.val.le_succ.trans hj)⟩

end PrimeFiltration.OneField
