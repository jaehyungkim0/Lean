import PrimeFiltration.PeriodSchur
import QL.Data.Basic.Loop

namespace PrimeFiltration.OneField
open QL Matrix

/-- Keep only selected indices as the state. Every test is recomputed from
the original matrix, so arithmetic sizes do not compound across steps. -/
noncomputable def advancePeriodPivots {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (selected : List (Fin r)) (j : Fin r) : List (Fin r) :=
  if periodSchur T B selected.get j j = 0 then selected else selected ++ [j]

noncomputable def choosePeriodPivots {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (order : List (Fin r)) : List (Fin r) :=
  order.foldl (advancePeriodPivots T B) []

noncomputable def factorFromPrefix {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (selected : List (Fin r)) (i : Fin selected.length) :
    (Fin n → ℚ) × (Fin r → Fin n → ℚ) :=
  let R := periodSchur T B (selected.take i.val).get
  let j := selected.get i
  (periodInverse T (R j j), R j)

/-- Recompute the factors from the chosen prefixes after the search. -/
noncomputable def recomputedPeriodFactors {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (order : List (Fin r)) :
    List ((Fin n → ℚ) × (Fin r → Fin n → ℚ)) :=
  List.ofFn (factorFromPrefix T B (choosePeriodPivots T B order))

private theorem getPivots_poly {Γ : Ctx} {r : Γ.ι → ℕ}
    {S : ∀ i, List (Fin (r i))} (hS : Poly Γ S) :
    Poly Γ fun i => (S i).get := by
  apply Poly.lam (PolyEnum.fin hS.un_length)
  exact hS.weaken.list_get_apply Poly.var

private theorem advancePeriodPivots_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {S : ∀ i, List (Fin (r i))} {j : ∀ i, Fin (r i)}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hT : Poly Γ T) (hB : Poly Γ B) (hS : Poly Γ S) (hj : Poly Γ j) :
    Poly Γ fun i => advancePeriodPivots (T i) (B i) (S i) (j i) := by
  have schur := periodSchur_poly hn hr (PolyEnum.fin hS.un_length) hT hB (getPivots_poly hS)
  have z : Poly Γ fun i => (0 : Fin (n i) → ℚ) := Poly.lam hn (Poly.const (0 : ℚ))
  unfold advancePeriodPivots
  poly

theorem choosePeriodPivots_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {order : ∀ i, List (Fin (r i))}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hT : Poly Γ T) (hB : Poly Γ B) (hOrder : Poly Γ order) :
    Poly Γ fun i => choosePeriodPivots (T i) (B i) (order i) := by
  unfold choosePeriodPivots
  refine Poly.foldl_grow hOrder Poly.nil
    (advancePeriodPivots_poly hn.weaken hr.weaken hT.weaken hB.weaken Poly.var.fst Poly.var.snd) ?_
  intro i selected j
  unfold advancePeriodPivots
  split
  · exact Nat.le_add_right _ _
  · exact (leafCount_concat ..).le

theorem recomputedPeriodFactors_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {order : ∀ i, List (Fin (r i))}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hT : Poly Γ T) (hB : Poly Γ B) (hOrder : Poly Γ order) :
    Poly Γ fun i => recomputedPeriodFactors (T i) (B i) (order i) := by
  let S := fun i => choosePeriodPivots (T i) (B i) (order i)
  have hS : Poly Γ S := choosePeriodPivots_poly hn hr hT hB hOrder
  let Δ := Γ.all fun i => Fin (S i).length
  have head : Poly Δ fun u => (S u.1).take u.2.1.val := Poly.var.fin_val.list_take hS.weaken
  have j : Poly Δ fun u => (S u.1).get u.2.1 := hS.weaken.list_get_apply Poly.var
  have R := periodSchur_poly hn.weaken hr.weaken (PolyEnum.fin head.un_length)
    hT.weaken hB.weaken (getPivots_poly head)
  have row := R.app j
  have entry := row.app j
  have pair := (periodInverse_poly hT.weaken entry).mk row
  have data : Poly Γ fun i (j : Fin (S i).length) => factorFromPrefix (T i) (B i) (S i) j :=
    Poly.lam (PolyEnum.fin hS.un_length) pair
  exact data.ofFn_fun

end PrimeFiltration.OneField
