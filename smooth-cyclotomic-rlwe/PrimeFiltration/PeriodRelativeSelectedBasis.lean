import PrimeFiltration.PeriodRelativeCoordinates
import PrimeFiltration.PeriodRelativeBasis

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

/-- Enumerate the selected periods in increasing input-index order. -/
def periodSelectedIndices {m : ℕ} [NeZero m] (S : Finset (Fin m)) (j : Fin S.card) : Fin m :=
  (S.sort (· ≤ ·)).getD j.val 0

set_option maxHeartbeats 1200000 in
theorem periodSelectedIndices_poly {Γ : Ctx} {m : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {S : ∀ i, Finset (Fin (m i))} (hm : PolyU Γ m) (hS : Poly Γ S) :
    Poly Γ fun i => periodSelectedIndices (S i) := by
  have _ := hm
  let Δ := Γ.all fun i => Fin (m i) × Fin (m i)
  have idx : Poly Δ fun i => i.2.1 := Poly.var
  have order : Poly Δ fun i => i.2.1.1 ≤ i.2.1.2 := Poly.fin_le idx.fst idx.snd
  have list : Poly Γ fun i => (S i).sort (· ≤ ·) := hS.finset_sort order
  let Ω := Γ.all fun i => Fin (S i).card
  have j : Poly Ω fun i => i.2.1 := Poly.var
  have d : Poly Ω fun i => (0 : Fin (m i.1)) := Poly.fin_zero
  have out : Poly Ω fun i => periodSelectedIndices (S i.1) i.2.1 :=
    list.weaken.list_getD j.fin_val d
  exact Poly.lam (PolyEnum.fin hS.finset_card) out


theorem periodSelectedIndices_range {m : ℕ} [NeZero m] (S : Finset (Fin m)) :
    Set.range (periodSelectedIndices S) = (S : Set (Fin m)) := by
  ext j
  simp only [Set.mem_range, Finset.mem_coe]
  let l := S.sort (· ≤ ·)
  have len : l.length = S.card := Finset.length_sort _
  have read (a : Fin S.card) : periodSelectedIndices S a = l.get (a.cast len.symm) := by
    unfold periodSelectedIndices
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (len.symm ▸ a.isLt)]
    rfl
  constructor
  · rintro ⟨a,rfl⟩
    rw [read]
    exact (Finset.mem_sort (s := S) (r := (· ≤ ·))).1 (List.get_mem l _)
  · intro h
    obtain ⟨a,ha⟩ := List.mem_iff_get.1 ((Finset.mem_sort (s := S) (r := (· ≤ ·))).2 h)
    exact ⟨a.cast len, (read _).trans (by simpa using ha)⟩

theorem periodSelectedIndices_injective {m : ℕ} [NeZero m] (S : Finset (Fin m)) :
    Function.Injective (periodSelectedIndices S) := by
  let l := S.sort (· ≤ ·)
  have len : l.length = S.card := Finset.length_sort _
  have uniq : l.Nodup := Finset.sort_nodup S (· ≤ ·)
  intro a b h
  apply (finCongr len.symm).injective
  apply uniq.injective_get
  unfold periodSelectedIndices at h
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (len.symm ▸ a.isLt),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (len.symm ▸ b.isLt)] at h

/-- The greedy output is an actual basis in the order returned by the
program. -/
theorem periodSelectedIndices_basis {F L : Type} [Field F] [Field L]
    [Algebra ℚ F] [Algebra ℚ L] [Algebra F L] [IsScalarTower ℚ F L]
    {m : ℕ} [NeZero m] (β : Basis (Fin m) ℚ L) (S : Finset (Fin m))
    (spec : S = indepRows F β) :
    ∃ b : Basis (Fin S.card) F L, ∀ j, b j = β (periodSelectedIndices S j) := by
  have full : Submodule.span F (Set.range β) = ⊤ := by
    apply top_unique
    intro x _
    rw [← β.sum_repr x]
    exact Submodule.sum_mem _ fun j _ => by
      rw [← algebraMap_smul F]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  have range : Set.range (β ∘ periodSelectedIndices S) = β '' (S : Set (Fin m)) := by
    rw [Set.range_comp, periodSelectedIndices_range]
  have span : ⊤ ≤ Submodule.span F (Set.range (β ∘ periodSelectedIndices S)) := by
    rw [range, spec, span_indepRows, full]
  have independent : LinearIndependent F (β ∘ periodSelectedIndices S) := by
    have h : LinearIndepOn F β (S : Set (Fin m)) := spec ▸ linearIndepOn_indepRows β
    let ids (j : Fin S.card) : (S : Set (Fin m)) := ⟨periodSelectedIndices S j,
      periodSelectedIndices_range S ▸ Set.mem_range_self j⟩
    have inj : Function.Injective ids := fun a b e =>
      periodSelectedIndices_injective S (congrArg Subtype.val e)
    exact h.comp ids inj
  exact ⟨Basis.mk independent span, fun j => congrFun (Basis.coe_mk independent span) j⟩

end PrimeFiltration.OneField
