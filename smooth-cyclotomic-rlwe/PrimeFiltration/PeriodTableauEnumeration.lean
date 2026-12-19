/- Column-by-column argument adapted from Anthropic, PBC, QL.P01.Data.WeylTime.
   Released under the Apache 2.0 license. -/
import QL.P01.Data.WeylTime

namespace PrimeFiltration.OneField

open QL QL.Weyl QL.Shape Matrix

set_option maxHeartbeats 2100000 in
/-- Enumerate the semistandard tableaux using their count, column count and
rank. Evaluating an already written factor requires no enumeration of flag
candidates for that factor's shape. -/
theorem periodTableauEnum {Γ : Ctx} {δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    (hν : Poly Γ ν) (hδ : PolyU Γ δ) (cols : PBd Γ fun i => (ν i).cols)
    (height : PBd Γ fun i => 2 ^ δ i) (dim : PBd Γ fun i => dimV (ν i)) :
    PolyEnum Γ fun i => SST (ν i) := by
  classical
  let P (i : Γ.ι) (a : Tab (ν i)) := Word.Semistandard a
  let c i := (ν i).cols
  have top := Poly.tab_top hν cols
  let places := PolyEnum.fin (PolyU.of_bd hν.shape_cols cols)
  have column : PolyEnum (Γ.all fun i => Fin (c i))
      fun p => IndexSubset (δ p.1) ((ν p.1).len p.2.1) :=
    .powersetCard (PolyEnum.fin hδ.weaken) (Poly.shape_len hν.weaken Poly.var).toPoly
      (height.weaken.of_le fun _ => by simp)
  have pred : Poly (Γ.all fun i => Tab (ν i)) fun p => P p.1 p.2.1 := Poly.var.word_semistandard
  have smallA : Small Γ (fun i => Tab (ν i)) fun _ _ => True := .tableau (hδ.bd.mul hδ.bd) cols
  obtain ⟨m, hm, b⟩ := smallA
  have small : Small Γ (fun i => List (Tab (ν i))) fun i L => L.length ≤ dimV (ν i) := by
    refine .of_le ((dim.mul hm).add (.const 1)) fun i L hl => ?_
    exact (leafCount_le_mul (u := L) fun a _ => b i a trivial).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _)
  have start (i) : P i (QL.top (ν i)) := semistandard_top _
  have card (i) : Nat.card (SST (ν i)) ≤ dimV (ν i) :=
    Nat.card_eq_fintype_card.trans_le (dimV_eq_card _).ge
  have members (i) (L : List (Tab (ν i))) (nodup : L.Nodup) (hL : ∀ a ∈ L, P i a) :
      L.length ≤ dimV (ν i) := length_le_dimV (card i) nodup hL
  have segmentsEq (i) : segments (ν i) (P i) = Enumeration.list.scanl (piStep (P i)) [QL.top (ν i)] := by
    unfold segments piStep
    congr!
  have trace : Poly Γ fun i => segments (ν i) (P i) := by
    simp only [segmentsEq]
    refine Poly.scanl_inv (fun i u L => L.Nodup ∧ ∀ a ∈ L, P i a ∧ ∀ j ∉ u, a j = QL.top (ν i) j) places
      (cols.of_le fun _ => (Enumeration.card_fin _).le) (top.cons .nil) (by simpa using start)
      (fun i u j v L split ⟨nodup, kept⟩ => ?_) (small.mono fun i L ⟨_,_,nodup,kept⟩ =>
        members i L nodup fun a ha => (kept a ha).1) (by poly [piStep])
    have new : j ∉ u := fun hj => (List.nodup_append.1 (split ▸ Enumeration.nodup)).2.2 j hj j (by simp) rfl
    refine ⟨nodup_piStep _ nodup fun a ha => (kept a ha).2 j new, fun a ha => ?_⟩
    obtain ⟨changed, pass⟩ := List.mem_filter.1 ha
    obtain ⟨a, aOld, changed⟩ := List.mem_flatMap.1 changed
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 changed
    refine ⟨@of_decide_eq_true _ (Classical.propDecidable _) pass, fun t ht => ?_⟩
    rw [List.mem_append, List.mem_singleton, not_or] at ht
    simpa [ht.2] using (kept a aOld).2 t ht.1
  have closed (i) (a : Tab (ν i)) (ha : P i a) (k) :
      P i (extendTop (min_le_right k _) fun j => a (j.castLE (min_le_right ..))) :=
    semistandard_extend _ fun _ _ e => ha _ _ e
  refine (trace.list_getLastD .nil).of_enc fun i => ?_
  rw [getLastD_segments (start i) (closed i), enc_enum_subtype]

end PrimeFiltration.OneField
