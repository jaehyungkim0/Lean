import PrimeFiltration.PeriodResidueLattice
import PrimeFiltration.PeriodFiltrationRowsCost

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Polynomial cost of the lattice product, using the actual written
multiplication table and the residue-cell cardinalities. -/
theorem writtenPeriodResidueLattice_poly {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    {counts : ∀ i, Fin (n i) → ℕ} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)} (hp : Poly Γ p) (hn : PolyU Γ n)
    (hδ : PolyU Γ δ) (hc : Poly Γ counts) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => writtenPeriodResidueLattice (p i) (counts i) (T i) (x i) := by
  classical
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hδ
  let eqn := en.sum (PolyEnum.const (ι := Unit))
  let ei := eqn.prod (PolyEnum.fin (hδ.un_mul hn))
  let Δ := Γ.all fun i => (Fin (n i) ⊕ Unit) × Fin (δ i * n i)
  have hrow : Poly Γ fun i => periodResidueKernelRows (p i) (counts i) := by
    apply Poly.lam eqn
    let E := Γ.all fun i => Fin (n i) ⊕ Unit
    let q (u : E.ι) := u.2.1
    have hq : Poly E q := Poly.var
    let B := E.ext (fun u => Fin (n u.1)) fun u j => q u = .inl j
    have left : Poly B fun v => periodResidueKernelRows (p v.1.1) (counts v.1.1) (.inl v.2.1) := by
      apply Poly.lam en.weaken.weaken
      have j : Poly B fun v => v.2.1 := Poly.var
      exact (Poly.ite' (Poly.var.eq j.weaken) (Poly.const (1 : ℤ)) (Poly.const 0)).int_add
        ((hc.weaken.weaken.app j).int_natCast.weaken)
    have right : Poly (E.ext (fun _ => Unit) fun u j => q u = .inr j)
        fun v => periodResidueKernelRows (p v.1.1) (counts v.1.1) (.inr v.2.1) :=
      Poly.fun_const en.weaken.weaken hp.weaken.weaken.int_natCast.int_neg
    exact (Poly.sumCases
      (f := fun (u : E.ι) j => periodResidueKernelRows (p u.1) (counts u.1) (.inl j))
      (g := fun (u : E.ι) j => periodResidueKernelRows (p u.1) (counts u.1) (.inr j))
      hq left right).congr fun u => by
        rcases u with ⟨_, ⟨j, _⟩⟩
        cases j <;> rfl
  have pair : Poly Δ fun u => u.2.1 := Poly.var
  have left := hrow.weaken.app pair.fst
  have right := (periodParentRows_poly hn hδ hx).weaken.app pair.snd
  have products : Poly Δ fun u j => periodProduct (T u.1)
      (fun k => (periodResidueKernelRows (p u.1) (counts u.1) u.2.1.1 k : ℚ))
      (periodParentRows (x u.1) u.2.1.2 j) := by
    apply Poly.lam er.weaken
    exact periodProduct_poly hT.weaken.weaken
      (Poly.lam en.weaken.weaken ((left.weaken.weaken.app Poly.var).rat_intCast))
      (right.weaken.app Poly.var)
  have zero : Poly Γ fun i => (0 : Fin (δ i) → Fin (n i) → ℚ) :=
    Poly.fun_const er (Poly.fun_const en (Poly.const (0 : ℚ)))
  exact Poly.zspan_range zero (Poly.lam ei products)

end PrimeFiltration.OneField
