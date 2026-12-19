import PrimeFiltration.PeriodModificationCarrier

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

theorem writtenPeriodModification_poly {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    {counts : ∀ i, Fin (n i) → ℕ} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {M : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (ZMod (p i))}
    (hp : Poly Γ p) (hn : PolyU Γ n)
    (hδ : PolyU Γ δ) (hc : Poly Γ counts) (hT : Poly Γ T) (hx : Poly Γ x) (hM : Poly Γ M) :
    Poly Γ fun i => writtenPeriodModification (counts i) (T i) (x i) (M i) := by
  classical
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hδ
  let basis i := writtenPeriodResidueBasis (p i) (counts i) (T i) (x i)
  let lift i := periodResidueRows (basis i) (M i)
  have hb : Poly Γ basis := writtenPeriodResidueBasis_poly hp hn hδ hc hT hx
  have hl : Poly Γ lift := by
    apply Poly.lam ed
    apply Poly.lam ed.weaken
    apply Poly.lam en.weaken.weaken
    let B := ((Γ.all fun i => Fin (δ i)).all fun u => Fin (δ u.1)).all
      fun u => Fin (n u.1.1)
    let term (u : B.ι) (a : Fin (δ u.1.1.1)) : ℚ :=
      (M u.1.1.1 u.1.1.2.1 a).val * basis u.1.1.1 a u.1.2.1 u.2.1
    refine (Poly.finset_sum (f := term) (Poly.const (1 : ℚ))
      (Poly.finset_univ ed.weaken.weaken.weaken) ?_).congr ?_
    · let E := B.ext (fun u => Fin (δ u.1.1.1)) fun _ a => a ∈ Finset.univ
      have coef : Poly E fun u => ((M u.1.1.1.1 u.1.1.1.2.1 u.2.1).val : ℚ) := by
        let A := Γ.all fun i => Fin (δ i)
        have index : Poly A fun u => u.2.1 := Poly.var
        have row : Poly A fun u => M u.1 u.2.1 :=
          Poly.matrix_app (Γ := A) hM.weaken index
        have entry : Poly E fun u => M u.1.1.1.1 u.1.1.1.2.1 u.2.1 :=
          row.weaken.weaken.weaken.app Poly.var
        exact entry.zmod_val.rat_natCast
      have point : Poly E fun u => basis u.1.1.1.1 u.2.1 u.1.1.2.1 u.1.2.1 :=
        ((hb.weaken.weaken.weaken.weaken.app Poly.var).app Poly.var.weaken.weaken).app Poly.var.weaken
      exact coef.rat_mul point
    · intro u
      simp [term, lift, periodResidueRows, mul_comm]
  let J := Γ.all fun i => Fin (n i) × Fin (δ i)
  have j : Poly J fun u => u.2.1 := Poly.var
  have one : Poly J fun u => (Pi.single u.2.1.1 (1 : ℚ) : Fin (n u.1) → ℚ) :=
    Poly.pi_single en.weaken j.fst (Poly.const 1) (Poly.const 0)
  have rows : Poly J fun u v => periodProduct (T u.1) (Pi.single u.2.1.1 1) (lift u.1 u.2.1.2 v) := by
    apply Poly.lam ed.weaken
    exact periodProduct_poly hT.weaken.weaken one.weaken
      ((hl.weaken.app j.snd).weaken.app Poly.var)
  have zero : Poly Γ fun i => (0 : Fin (δ i) → Fin (n i) → ℚ) :=
    Poly.fun_const ed (Poly.fun_const en (Poly.const (0 : ℚ)))
  exact (Poly.zspan_range zero (Poly.lam (en.prod ed) rows)).zsup
    (writtenPeriodResidueLattice_poly hp hn hδ hc hT hx)
    (fun _ => Submodule.fg_span (Set.finite_range _)) (fun _ => Submodule.fg_span (Set.finite_range _))

end PrimeFiltration.OneField
