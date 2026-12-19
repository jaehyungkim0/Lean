import PrimeFiltration.PeriodImprovementCutState
import PrimeFiltration.PeriodImprovementAdvanceRelation

namespace PrimeFiltration.OneField

open QL QL.Shape Matrix Module

/-- Apply all accumulated field equations at once to the original written
lattice. The result agrees with successive exact intersections. -/
def writtenImprovementCutHistory {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (X : WrittenImprovementState n r) (l : List (Fin r → Fin n → ℚ)) :
    WrittenImprovementState n r :=
  X ⊓ LinearMap.ker (LinearMap.pi fun i : Fin l.length => periodWrittenDot T l[i])

theorem writtenImprovementCutHistory_mem {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (X : WrittenImprovementState n r) (l : List (Fin r → Fin n → ℚ)) (x : Fin r → Fin n → ℚ) :
    x ∈ writtenImprovementCutHistory T X l ↔ x ∈ X ∧ ∀ f ∈ l, periodWrittenDot T f x = 0 := by
  change x ∈ X ∧ (fun i : Fin l.length => periodWrittenDot T l[i] x) = 0 ↔ _
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h f hf
    obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.1 hf
    exact congrFun h ⟨i, bound⟩
  · intro h
    funext i
    exact h _ (List.getElem_mem _)

@[simp] theorem writtenImprovementCutHistory_nil {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (X : WrittenImprovementState n r) : writtenImprovementCutHistory T X [] = X := by
  ext x
  simp [writtenImprovementCutHistory_mem]

theorem writtenImprovementCutHistory_cons {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (X : WrittenImprovementState n r) (l : List (Fin r → Fin n → ℚ)) (ξ χ : Fin r → Fin n → ℚ)
    (z : Fin n → ℚ) :
    writtenImprovementCut T (writtenImprovementCutHistory T X l) ξ χ z =
      writtenImprovementCutHistory T X (writtenImprovementEquation T ξ χ z :: l) := by
  ext x
  change (x ∈ writtenImprovementCutHistory T X l ∧
    periodWrittenDot T (writtenImprovementEquation T ξ χ z) x = 0) ↔ _
  simp only [writtenImprovementCutHistory_mem, List.forall_mem_cons]
  tauto

set_option maxHeartbeats 1200000 in
theorem writtenImprovementCutHistory_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {X : ∀ i, WrittenImprovementState (n i) (r i)}
    {l : ∀ i, List (Fin (r i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG) (hl : Poly Γ l) :
    Poly Γ fun i => writtenImprovementCutHistory (T i) (X i) (l i) := by
  have zero : Poly Γ fun i => (0 : Fin (n i) → ℚ) := Poly.lam (PolyEnum.fin hn) (Poly.const 0)
  have hlen := hl.un_length
  have zeroDomain : Poly Γ fun i => (0 : Fin (r i) → Fin (n i) → ℚ) :=
    Poly.lam (PolyEnum.fin hr) zero.weaken
  have zeroRange : Poly Γ fun i => (0 : Fin (l i).length → Fin (n i) → ℚ) :=
    Poly.lam (PolyEnum.fin hlen) zero.weaken
  refine Poly.zinf_ker zeroRange hX ?_ fg zeroDomain
  let Δ := Γ.all fun i => Fin (r i) → Fin (n i) → ℚ
  let Ω := Δ.all fun i => Fin (l i.1).length
  apply Poly.lam (PolyEnum.fin hlen).weaken
  have atRow : Poly Ω fun i => (l i.1.1)[i.2.1] := hl.weaken.weaken.list_get_apply Poly.var
  have x : Poly Ω fun i => i.1.2.1 := Poly.var.weaken
  exact (periodDotProduct_poly hn.weaken.weaken hr.weaken.weaken hT.weaken.weaken atRow x).congr
    fun _ => (periodWrittenDot_apply _ _ _).symm

end PrimeFiltration.OneField
