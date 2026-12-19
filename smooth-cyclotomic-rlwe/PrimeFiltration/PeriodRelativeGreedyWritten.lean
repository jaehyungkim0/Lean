import PrimeFiltration.PeriodRelativeGreedy

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField
open scoped PRing

theorem periodRelativeBlocks_poly {Γ : Ctx} {n m : Γ.ι → ℕ}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hT : Poly Γ T) (hE : Poly Γ E) :
    Poly Γ fun i => periodRelativeBlocks (T i) (E i) := by
  let Ω := Γ.all fun i => Fin (m i * n i)
  let em := PolyEnum.fin hm
  have ix : Poly Ω fun a => finProdFinEquiv.symm a.2.1 :=
    hn.toPoly.weaken.fin_prodEquiv_symm Poly.var
  have col : Poly Ω fun a => (E a.1).col (finProdFinEquiv.symm a.2.1).2 :=
    Poly.lam em.weaken (hE.weaken.weaken.mapp Poly.var ix.snd.weaken)
  have single : Poly Ω fun a =>
      (Pi.single (finProdFinEquiv.symm a.2.1).1 (1 : ℚ) : Fin (m a.1) → ℚ) :=
    Poly.pi_single (a := fun _ => (1 : ℚ)) em.weaken ix.fst (Poly.const (1 : ℚ)) (Poly.const (0 : ℚ))
  exact Poly.lam (PolyEnum.fin (hm.un_mul hn)) (periodProduct_poly hT.weaken single col)

theorem periodRelativeSelection_poly {Γ : Ctx} {n m : Γ.ι → ℕ} [∀ i, NeZero (n i)]
    {rows : ∀ i, Fin (m i * n i) → Fin (m i) → ℚ}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hrows : Poly Γ rows) :
    Poly Γ fun i => periodRelativeSelection (n := n i) (m := m i) (rows i) := by
  have chosen := Poly.indepRows (Poly.const (1 : ℚ)) hrows
    (hκ := PolyEnum.fin (hm.un_mul hn))
  let Δ := Γ.all fun i => Fin (m i)
  have idx : Poly Δ fun i => finProdFinEquiv (i.2.1, (0 : Fin (n i.1))) :=
    hn.toPoly.weaken.fin_prodEquiv (Poly.var.mk Poly.fin_zero)
  have test : Poly Δ fun i => finProdFinEquiv (i.2.1, (0 : Fin (n i.1))) ∈ indepRows ℚ (rows i.1) :=
    Poly.finset_mem idx chosen.weaken
  exact (Poly.finset_univ (PolyEnum.fin hm)).finset_filter
    (test.le (Ctx.Le.extMono (fun _ _ _ => trivial)))

variable {p n m : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K} {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L}
    {A : Fin n → Finset (ZMod p)} {B : Fin m → Finset (ZMod p)}

theorem periodRelativeBlocks_spec (hz : IsPrimitiveRoot ζ p) (h : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sB : ∀ i, (B i).card = finrank L K) (j : Fin m) (a : Fin n) :
    let T := periodMultiplicationTable p (fun k => (B k).image ZMod.val)
    let E := periodInclusionMatrix p (fun k => (A k).image ZMod.val) (fun k => (B k).image ZMod.val)
    β.equivFun.symm (periodRelativeBlocks T E (finProdFinEquiv (j,a))) =
      IntermediateField.inclusion h (α a) * β j := by
  intro T E
  have col : E.col a = β.equivFun (IntermediateField.inclusion h (α a)) :=
    funext fun i => periodInclusionMatrix_entry hz h hA hB sB i a
  have unit : Pi.single j (1 : ℚ) = β.equivFun (β j) := by
    funext i
    simp only [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply]
    by_cases e : j = i <;> simp [e]
  unfold periodRelativeBlocks
  rw [Equiv.symm_apply_apply, col, unit, decode_periodProduct hz hB sB,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, mul_comm]

/-- The computational selector, applied to the two presentations, has the
same index set as the relative greedy basis. -/
theorem periodRelativePeriodSelection_spec [NeZero n] (hz : IsPrimitiveRoot ζ p) (h : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sB : ∀ i, (B i).card = finrank L K) :
    letI : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let T := periodMultiplicationTable p (fun k => (B k).image ZMod.val)
    let E := periodInclusionMatrix p (fun k => (A k).image ZMod.val) (fun k => (B k).image ZMod.val)
    periodRelativeSelection (periodRelativeBlocks T E) = indepRows F β := by
  intro T E
  let : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion h)
  exact periodRelativeSelection_eq α β _ (periodRelativeBlocks_spec hz h hA hB sB)

end PrimeFiltration.OneField
