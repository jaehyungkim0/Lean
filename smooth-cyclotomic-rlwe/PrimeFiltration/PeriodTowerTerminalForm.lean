import PrimeFiltration.PeriodDyadicScaleForm
import PrimeFiltration.PeriodCalculusMapsCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField

/-- Select the integral form from the root for the first fundamental
shape, in the child's written lattice coordinates. -/
noncomputable def periodTowerTerminalForm {n δ : ℕ} (hδ : 0 < δ)
    (m : WrittenNormalizedMajorant n (writtenShapeRank (ω δ 1))) :
    Matrix (Fin δ) (Fin δ) (Fin n → ℚ) :=
  let e := (SST.oneEquiv hδ).symm.trans (Enumeration.equiv (SST (ω δ 1))).symm
  m.1.submatrix e e

theorem periodTowerTerminalForm_spec {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    (α : Basis (Fin n) ℚ F) (hδ : 0 < δ)
    (m : WrittenNormalizedMajorant n (writtenShapeRank (ω δ 1))) :
    (periodTowerTerminalForm hδ m).map α.equivFun.symm =
      (decodeWeylMajorant α ⟨ω δ 1,m⟩).2.φ.submatrix (SST.oneEquiv hδ).symm (SST.oneEquiv hδ).symm := rfl

/-- The terminal form is a written submatrix selection. -/
theorem periodTowerTerminalForm_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {m : ∀ i, WrittenNormalizedMajorant (n i) (writtenShapeRank (ω (δ i) 1))}
    (hδ : PolyU Γ δ) (pos : ∀ i, 0 < δ i)
    (ew : PolyEnum Γ fun i => SST (ω (δ i) 1)) (hm : Poly Γ m) :
    Poly Γ fun i => periodTowerTerminalForm (pos i) (m i) := by
  let ed := PolyEnum.fin hδ
  have w := Poly.shape_ω hδ (Poly.const 1)
  have column : Poly (Γ.all fun i => Fin (δ i)) fun p => (SST.oneEquiv (pos p.1)).symm p.2.1 :=
    Poly.subtypeMk (Poly.lam (.fin (PolyU.of_bd w.shape_cols
      ((PBd.const 1).of_le fun _ => cols_ω_le 1)).weaken)
      (PolyT.congr (Poly.finset_singleton Poly.var).weaken fun _ => rfl))
  have ind : Poly (Γ.all fun i => Fin (δ i)) fun p =>
      (Enumeration.equiv (SST (ω (δ p.1) 1))).symm ((SST.oneEquiv (pos p.1)).symm p.2.1) :=
    Poly.enumEquiv_symm ew.weaken column
  exact Poly.submatrix ed ed hm.fst ind ind

end PrimeFiltration.OneField
