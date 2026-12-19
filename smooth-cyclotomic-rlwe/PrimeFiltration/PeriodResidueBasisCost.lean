import PrimeFiltration.PeriodResidueBasis

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

theorem writtenResidueBasisFromLattice_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {Q : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hx : Poly Γ x) (hQ : Poly Γ Q)
    (fg : ∀ i, (Q i).FG) : Poly Γ fun i => writtenResidueBasisFromLattice (Q i) (x i) := by
  classical
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hδ
  let Δ := Γ.all fun i => Fin (δ i)
  let l (u : Δ.ι) := List.ofFn fun j : Fin (n u.1) =>
    periodParentRows (x u.1) (finProdFinEquiv (u.2.1,j))
  have hl : Poly Δ l := by
    apply Poly.ofFn_fun
    apply Poly.lam en.weaken
    exact (periodParentRows_poly hn hδ hx).weaken.weaken.app (by poly)
  let E := Δ.ext (fun u => Fin (δ u.1) → Fin (n u.1) → ℚ) fun u row => row ∈ l u
  have member : Poly E fun v => v.2.1 ∈ Q v.1.1 :=
    Poly.zmem Poly.var hQ.weaken.weaken (fun v : E.ι => fg v.1.1)
  have test : Poly E fun v => decide (v.2.1 ∉ Q v.1.1) := member.not.decide
  have zero : Poly Γ fun i => (0 : Fin (δ i) → Fin (n i) → ℚ) :=
    Poly.fun_const er (Poly.fun_const en (Poly.const (0 : ℚ)))
  exact Poly.lam er ((hl.list_find? test).option_getD zero.weaken)


theorem writtenPeriodResidueBasis_poly {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    {counts : ∀ i, Fin (n i) → ℕ} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)} (hp : Poly Γ p) (hn : PolyU Γ n)
    (hδ : PolyU Γ δ) (hc : Poly Γ counts) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => writtenPeriodResidueBasis (p i) (counts i) (T i) (x i) :=
  writtenResidueBasisFromLattice_poly hn hδ hx (writtenPeriodResidueLattice_poly hp hn hδ hc hT hx)
    (fun _ => Submodule.fg_span (Set.finite_range _))

end PrimeFiltration.OneField
