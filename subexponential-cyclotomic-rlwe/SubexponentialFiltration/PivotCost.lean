import SubexponentialFiltration.RecoverIntegralLine
import SubexponentialFiltration.ReconstructionCost
import QL.Data.Matrix.Elim

namespace SubexponentialFiltration

open QL Matrix

theorem firstPivot_poly {Γ : Ctx} {d p : Γ.ι → ℕ}
    {a : ∀ i, Fin (d i) → ZMod (p i)}
    (hd : PolyU Γ d) (hp : Poly Γ p) (ha : Poly Γ a) :
    Poly Γ fun i => firstPivot (a i) := by
  unfold firstPivot
  exact (Poly.list_finRange hd).list_find?
    ((ha.weaken.app Poly.var).ne hp.weaken.zmod_zero).decide

theorem residuePivotColumns_poly {Γ : Ctx} {d u p : Γ.ι → ℕ} [∀ i, Fact (p i).Prime]
    {a : ∀ i, List (Fin (d i+1) → ZMod (p i))}
    (hd : PolyU Γ d) (hu : PolyU Γ u) (hp : Poly Γ p) (ha : Poly Γ a) :
    Poly Γ fun i => residuePivotColumns (u := u i) (a i) := by
  let E (i : Γ.ι) := Echelon.orthList (d i+1) (Echelon.orthList (d i+1) (a i))
  have hE : Poly Γ E :=
    Poly.orthList_field hp.zmod_one (.zmod hp) hd.un_succ
      (Poly.orthList_field hp.zmod_one (.zmod hp) hd.un_succ ha)
  unfold residuePivotColumns
  refine Poly.dite (R := fun i => (E i).length = u i) (hE.list_length.eq hu.toPoly) ?_ Poly.none
  apply Poly.some
  let Δ := Γ.sub (fun i => (E i).length = u i)
  apply Poly.lam (PolyEnum.fin (Γ := Δ) hu.weakenSub)
  let Ω := Δ.all fun i => Fin (u i.1)
  have j : Poly Ω (fun i => i.2.1) := Poly.var
  have row : Poly Ω fun i => (E i.1.1).get (i.2.1.cast i.1.2.symm) :=
    (hE.weakenSub.weaken.list_getElem_fin j (h := fun i => i.1.2.symm ▸ i.2.1.isLt))
  exact (firstPivot_poly hd.un_succ.weakenSub.weaken hp.weakenSub.weaken row).option_getD
    Poly.fin_zero

theorem pivotUnits_poly {Γ : Ctx} {d u : Γ.ι → ℕ}
    {X : ∀ i, Submodule ℤ (Fin (d i) → ℤ)} {piv : ∀ i, Fin (u i) → Fin (d i)}
    (hd : PolyU Γ d) (hu : PolyU Γ u) (hX : Poly Γ X) (hp : Poly Γ piv) :
    Poly Γ fun i => pivotUnits (X i) (piv i) := by
  unfold pivotUnits
  let eu := PolyEnum.fin hu
  let ed := PolyEnum.fin hd
  apply Poly.matrix_of
  apply Poly.lam eu
  let Δ := Γ.all fun i => Fin (u i)
  have j : Poly Δ (fun i => i.2.1) := Poly.var
  have basis : Poly Δ (fun i => (Pi.single i.2.1 (1 : ℤ) : Fin (u i.1) → ℤ)) :=
    Poly.pi_single eu.weaken j (QL.Poly.const (1:ℤ)) (QL.Poly.const (0:ℤ))
  have restr : Poly (Δ.all fun i => Fin (d i.1) → ℤ)
      (fun i => restrictPivots (piv i.1.1) i.2.1) :=
    by
      let Ω := Δ.all fun i => Fin (d i.1) → ℤ
      have x : Poly Ω (fun i => i.2.1) := Poly.var
      refine Poly.lam eu.weaken.weaken ?_
      exact x.weaken.app (hp.weaken.weaken.weaken.app Poly.var)
  let z : Poly Δ (fun i => (0 : Fin (d i.1) → ℤ)) := Poly.pi_zero ed.weaken (QL.Poly.const (0 : ℤ))
  let w : Poly Δ (fun i => (0 : Fin (u i.1) → ℤ)) := Poly.pi_zero eu.weaken (QL.Poly.const (0 : ℤ))
  exact hX.weaken.zSolve restr basis z w

end SubexponentialFiltration
