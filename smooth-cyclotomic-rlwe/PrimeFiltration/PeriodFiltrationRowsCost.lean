import PrimeFiltration.PeriodExactOutput

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

theorem periodParentRows_poly {Γ : Ctx} {n δ : Γ.ι → ℕ} {x : ∀ i, WrittenLattice (n i) (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hx : Poly Γ x) :
    Poly Γ fun i => periodParentRows (x i) := by
  let ed := PolyEnum.fin (hδ.un_mul hn)
  let en := PolyEnum.fin hn
  let ea := PolyEnum.fin hδ
  apply Poly.lam ed
  have ij : Poly (Γ.all fun i => Fin (δ i*n i)) fun p => finProdFinEquiv.symm p.2.1 := by
    poly
  have ideal := hx.fst.weaken.app ij.fst
  have values := ideal.snd.app ij.snd
  have row : Poly (Γ.all fun i => Fin (δ i*n i)) fun p a =>
      ((x p.1).1 ((finProdFinEquiv.symm p.2.1).1)).2 ((finProdFinEquiv.symm p.2.1).2) a /
        ((((x p.1).1 ((finProdFinEquiv.symm p.2.1).1)).1 : ℕ) : ℚ) := by
    apply Poly.lam en.weaken
    exact (values.weaken.app Poly.var).rat_intCast.rat_div ideal.fst.weaken.rat_natCast
  have zero : Poly Γ fun i => (0 : Fin (n i) → ℚ) := Poly.fun_const en (Poly.const (0 : ℚ))
  exact Poly.pi_single ea.weaken ij.fst row zero.weaken

theorem writtenFiltrationRows_poly {Γ : Ctx} {n δ : Γ.ι → ℕ} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {Y : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hx : Poly Γ x) (hY : Poly Γ Y) :
    Poly Γ fun i => writtenFiltrationRows (x i) (Y i) := by
  let rows := periodParentRows_poly hn hδ hx
  let er := PolyEnum.fin hY.un_zrank
  let b := hY.rankBasis er
  exact (Poly.lam er (Poly.ofFn_fun (Poly.intSolve rows.weaken (b.weaken.app Poly.var)))).ofFn_fun

theorem writtenPeriodFiltration_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {U : ∀ i, HermitianLattice (F i) (Fin (δ i))}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {W : ∀ i, List (WrittenSaturated (θ i) (U i))}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hx : Poly Γ x) (hW : Poly Γ W) :
    Poly Γ fun i => writtenPeriodFiltration (T i) (x i) (W i) :=
  (writtenExactVertices_poly hn hδ hT hx.snd hW).list_map
    (writtenFiltrationRows_poly hn.weaken hδ.weaken hx.weaken Poly.var.val)

end PrimeFiltration.OneField
