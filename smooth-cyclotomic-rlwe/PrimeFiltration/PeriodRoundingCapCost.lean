import PrimeFiltration.PeriodTableauRoundingTrial

namespace PrimeFiltration.OneField
open QL Matrix

theorem writtenRoundingCap_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)} {ρ : Γ.ι → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hH : Poly Γ H) (hρ : Poly Γ ρ) :
    Poly Γ fun i => writtenRoundingCap (ρ i) (H i) := by
  let er := PolyEnum.fin hr
  let en := PolyEnum.fin hn
  let eb := PolyEnum.fin (hr.un_add hr)
  have zero : Poly Γ fun i => (0 : Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)) :=
    Poly.lam er (Poly.lam er.weaken (Poly.lam en.weaken.weaken (Poly.const 0)))
  have blocks := Poly.fromBlocks hH zero zero hH
  have s : Poly (Γ.all fun i => Fin (r i+r i)) fun p => finSumFinEquiv.symm p.2.1 :=
    hr.toPoly.weaken.fin_sumEquiv_symm Poly.var
  have flat := Poly.submatrix (e := fun _ => ⇑finSumFinEquiv.symm) (e' := fun _ => ⇑finSumFinEquiv.symm)
    eb eb blocks s s
  apply Poly.lam eb
  apply Poly.lam eb.weaken
  apply Poly.lam en.weaken.weaken
  exact hρ.weaken.weaken.weaken.rat_mul
    (((flat.weaken.weaken.weaken.app Poly.var.weaken.weaken).app Poly.var.weaken).app Poly.var)

end PrimeFiltration.OneField
