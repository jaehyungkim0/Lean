import Mathlib.Data.ZMod.Basic
import QL.LinAlg.Echelon.Reduced

namespace SubexponentialFiltration

open QL Submodule Matrix Module

def firstPivot {d : ℕ} {K : Type} [Zero K] [DecidableEq K] (a : Fin d → K) : Option (Fin d) :=
  (List.finRange d).find? fun j => a j ≠ 0

theorem firstPivot_spec {d : ℕ} {K : Type} [Zero K] [DecidableEq K] {a : Fin d → K}
    {j : Fin d} (h : LeadsAt a j) : firstPivot a = some j := by
  have found : (firstPivot a).isSome := List.find?_isSome.mpr ⟨j, List.mem_finRange j, by simpa using h.2⟩
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp found
  have hkl : (List.finRange d).find? (fun t => decide (a t ≠ 0)) = some k := hk
  have nk : a k ≠ 0 := of_decide_eq_true (List.find?_some (p := fun t : Fin d => decide (a t ≠ 0)) hkl)
  obtain ⟨_,before,tail,split,pre⟩ := List.find?_eq_some_iff_append.mp hkl
  have pos : before.length = k.val := by
    have idx : before.length < (List.finRange d).length := by rw [split]; simp
    have get : (List.finRange d)[before.length] = k := by
      simp [split,List.getElem_append_right]
    have e := congrArg Fin.val get
    simpa only [List.getElem_finRange,Fin.val_cast] using e
  have lead : LeadsAt a k := by
    refine ⟨fun i hi => ?_,nk⟩
    have il : i.val < before.length := by rw [pos]; exact hi
    have e : before[i.val] = i := by
      have eq : (List.finRange d)[i.val] = before[i.val] := by simp [split,List.getElem_append_left,il]
      rw [List.getElem_finRange] at eq
      exact eq.symm
    have z := pre before[i.val] (List.getElem_mem il)
    simpa [e] using z
  exact hk.trans (congrArg some (lead.unique h))

/-- Choose pivot columns by reduced row echelon form over the residue
field. Returning an option also covers inputs of unexpected rank. -/
def residuePivotColumns {d u : ℕ} {K : Type} [Field K] [DecidableEq K]
    (rows : List (Fin (d+1) → K)) : Option (Fin u → Fin (d+1)) :=
  let echelon := Echelon.orthList (d+1) (Echelon.orthList (d+1) rows)
  if h : echelon.length = u then
    some (fun i => (firstPivot (echelon.get (i.cast h.symm))).getD 0)
  else none

theorem residuePivotColumns_spec {d u : ℕ} {K : Type} [Field K] [DecidableEq K]
    (rows : List (Fin (d+1) → K)) (rank : finrank K (Submodule.span K {x | x ∈ rows}) = u) :
    ∃ piv : Fin u → Fin (d+1), residuePivotColumns rows = some piv ∧
      ∀ i : Fin u, ∃ v ∈ Submodule.span K {x | x ∈ rows},
        (fun j => v (piv j)) = Pi.single i 1 := by
  let A := Echelon.orthList (d+1) (Echelon.orthList (d+1) rows)
  have span : Submodule.span K {x | x ∈ A} = Submodule.span K {x | x ∈ rows} := by
    dsimp only [A]
    rw [Echelon.span_orthList,Echelon.span_orthList,Submodule.perp_perp]
  have red := Echelon.isReducedList_orthList (Echelon.orthList (d+1) rows)
  have dimA : finrank K (Submodule.span K {x | x ∈ A}) = u := by rw [span]; exact rank
  have len : A.length = u := red.finrank_span.symm.trans dimA
  let e (i : Fin u) := i.cast len.symm
  let v (i : Fin u) := A.get (e i)
  choose piv hp using fun i => exists_leadsAt (v := v i)
    (ne_of_mem_of_not_mem (List.get_mem A (e i)) red.zero_notMem)
  refine ⟨piv,?_,?_⟩
  · unfold residuePivotColumns
    change (if h : A.length = u then some (fun i : Fin u => (firstPivot (A.get (i.cast h.symm))).getD 0) else none) = _
    rw [dite_eq_left len]
    apply congrArg some
    funext i
    rw [show A.get (i.cast len.symm) = v i from rfl,firstPivot_spec (hp i),Option.getD_some]
  · intro i
    refine ⟨v i,span ▸ Submodule.subset_span (List.get_mem A (e i)),?_⟩
    funext j
    change v i (piv j) = (Pi.single i (1 : K) : Fin u → K) j
    have hi : (Matrix.of A.get).IsLeadingEntry (e i) (piv i) := hp i
    have hj : (Matrix.of A.get).IsLeadingEntry (e j) (piv j) := hp j
    rcases lt_trichotomy i j with lt | rfl | lt
    · rw [Pi.single_eq_of_ne lt.ne.symm]
      exact red.echelon.eq_zero (i₁ := e i) (by exact lt) hj
    · rw [Pi.single_eq_same]
      exact red.echelon.eq_one hi
    · rw [Pi.single_eq_of_ne lt.ne]
      exact (hp i).1 _ (red.echelon.isRowEchelon.lt_of_isLeadingEntry (by exact lt) hj hi)

end SubexponentialFiltration
