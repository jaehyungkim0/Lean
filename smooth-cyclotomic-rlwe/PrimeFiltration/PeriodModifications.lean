import PrimeFiltration.PeriodResidueBasisCost
import QL.P01.Exact.Count
import QL.Data.Matrix.Elim

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

section Rows

variable {p δ : ℕ} {O V : Type} [CommRing O] [AddCommGroup V] [Module O V]

/-- Lift residue coordinates using the canonical integer representatives. -/
def periodResidueRows (x : Fin δ → V) (M : Matrix (Fin δ) (Fin δ) (ZMod p)) (i : Fin δ) : V :=
  ∑ j, (M i j).val • x j

/-- The intrinsic residue subspace represented by a field matrix. -/
def periodRowSubspace (q : Ideal O) (U : Submodule O V) (x : Fin δ → V)
    (M : Matrix (Fin δ) (Fin δ) (ZMod p)) : Submodule (O ⧸ q) (Residue q U) :=
  Residue.image q U (Submodule.span O (Set.range (periodResidueRows x M)))

variable {q : Ideal O} {U : Submodule O V} {x : Fin δ → V}

private theorem periodResidueRows_mem (hx : ∀ j, x j ∈ U)
    (M : Matrix (Fin δ) (Fin δ) (ZMod p)) (i : Fin δ) : periodResidueRows x M i ∈ U :=
  Submodule.sum_mem _ fun j _ => nsmul_mem (hx j) _

theorem preimage_periodRowSubspace (hx : ∀ j, x j ∈ U)
    (M : Matrix (Fin δ) (Fin δ) (ZMod p)) :
    Residue.preimage q U (periodRowSubspace q U x M) =
      Submodule.span O (Set.range (periodResidueRows x M)) ⊔ q • U :=
  Residue.preimage_image (Submodule.span_le.2 (Set.range_subset_iff.2 (periodResidueRows_mem hx M)))

theorem periodRowSubspace_eq_span (hx : ∀ j, x j ∈ U)
    (M : Matrix (Fin δ) (Fin δ) (ZMod p)) :
    periodRowSubspace q U x M = Submodule.span (O ⧸ q)
      (Set.range fun i => ∑ j, (M i j).val • (Submodule.Quotient.mk ⟨x j, hx j⟩ : Residue q U)) := by
  have e (i) : (Submodule.Quotient.mk ⟨_, periodResidueRows_mem hx M i⟩ : Residue q U) =
      ∑ j, (M i j).val • Submodule.Quotient.mk ⟨x j, hx j⟩ := by
    simp only [← Submodule.mkQ_apply, ← map_nsmul, ← map_sum]
    exact congrArg _ (Subtype.ext (by simp [periodResidueRows]))
  refine le_antisymm ?_ (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    ⟨⟨_, periodResidueRows_mem hx M i⟩, Submodule.subset_span ⟨i, rfl⟩, e i⟩))
  rintro _ ⟨y, hy, rfl⟩
  refine (Residue.mem_preimage.1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ?_) hy)).2
  exact Residue.mem_preimage.2 ⟨periodResidueRows_mem hx M i, Submodule.subset_span ⟨i, (e i).symm⟩⟩

/-- Every residue subspace is represented by a written matrix. In a fixed
rank the full matrix enumeration has cardinality p to the rank squared. -/
theorem periodRowSubspace_surjective [Fact p.Prime] (e : ZMod p ≃+* O ⧸ q)
    (hx : IsResidueBasis q U x) :
    Function.Surjective (periodRowSubspace (p := p) q U x) := by
  let : Field (O ⧸ q) := (e.symm.toMulEquiv.isField (Field.toIsField (ZMod p))).toField
  let b := Basis.mk hx.linearIndependent hx.span_eq.ge
  intro S
  obtain ⟨B, hB, _⟩ := Submodule.existsUnique_isReducedRowEchelon (S.map b.equivFun.toLinearMap)
  obtain ⟨A, rfl⟩ := e.mapMatrix.surjective B
  have he (a : ZMod p) : e a = a.val := by
    rw [← map_natCast e, ZMod.natCast_zmod_val]
  refine ⟨A, ?_⟩
  rw [periodRowSubspace_eq_span hx.mem, ← (Submodule.map_injective_of_injective b.equivFun.injective).eq_iff,
    Submodule.map_span, ← Set.range_comp, ← hB.2]
  apply congrArg (Submodule.span (O ⧸ q))
  apply congrArg Set.range
  funext i
  refine (b.equivFun.eq_symm_apply.1 ?_).trans rfl
  simp [b, he, Nat.cast_smul_eq_nsmul, -ZMod.natCast_val]

end Rows

end PrimeFiltration.OneField
