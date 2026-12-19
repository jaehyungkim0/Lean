import PrimeFiltration.PeriodPseudoBasisVector

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

set_option maxHeartbeats 1600000 in
theorem periodPrefixMultiple_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {X : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)} {j : ∀ i, Fin (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hj : Poly Γ j) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG)
    (inj : ∀ i, Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows (X i) (j i)))) :
    Poly Γ fun i => periodPrefixMultiple (T i) (X i) (j i) := by
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hδ
  let W i := periodPrefix (X i) ((j i).val+1)
  let a i := rankBasis (n i) (writtenPeriodIdealInverse (T i) (periodPrefixIdealRows (X i) (j i)))
  have hW : Poly Γ W :=
    periodPrefix_poly (k := fun i => (j i).val+1) hn hδ (hj.fin_val.nat_add (Poly.const 1)) hX fg
  have zero : Poly Γ fun i => (0 : Fin (n i) → ℚ) := Poly.fun_const en (Poly.const 0)
  have zz : Poly Γ fun i => (0 : Fin (δ i) → Fin (n i) → ℚ) := Poly.fun_const ed zero
  have hrows : Poly Γ fun i => periodPrefixIdealRows (X i) (j i) :=
    (periodPrefixIdealWritten_poly (X := X) (j := j) hn hδ hj hX fg).rankBasis en
  have hInverse : Poly Γ fun i => writtenPeriodIdealInverse (T i) (periodPrefixIdealRows (X i) (j i)) :=
    writtenPeriodIdealInverse_poly (T := T) (b := fun i => periodPrefixIdealRows (X i) (j i)) hn hT hrows inj
  have ha : Poly Γ a := hInverse.rankBasis en
  let ev := hW.enum_zrank zz
  let e := en.prod ev
  let Δ := Γ.all fun i => Fin (n i) × Fin (finrank ℤ (W i))
  have ix : Poly Δ fun u => u.2.1 := Poly.var
  have uu : Poly Δ fun u => a u.1 u.2.1.1 := ha.weaken.app ix.fst
  have vv : Poly Δ fun u => zgen (W u.1) u.2.1.2 := hW.zgen.weaken.app ix.snd
  have rows : Poly Δ fun u k => periodProduct (T u.1) (a u.1 u.2.1.1) (zgen (W u.1) u.2.1.2 k) := by
    apply Poly.lam ed.weaken
    exact periodProduct_poly hT.weaken.weaken uu.weaken (vv.weaken.app Poly.var)
  exact Poly.zspan_range zz (Poly.lam e rows)

set_option maxHeartbeats 900000 in
theorem periodPrefixVector_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {X : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)} {j : ∀ i, Fin (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hj : Poly Γ j) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG)
    (inj : ∀ i, Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows (X i) (j i)))) :
    Poly Γ fun i => periodPrefixVector (T i) (X i) (j i) := by
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hδ
  have zero : Poly Γ fun i => (0 : Fin (n i) → ℚ) := Poly.fun_const en (Poly.const 0)
  have zz : Poly Γ fun i => (0 : Fin (δ i) → Fin (n i) → ℚ) := Poly.fun_const ed zero
  have hM : Poly Γ fun i => periodPrefixMultiple (T i) (X i) (j i) :=
    periodPrefixMultiple_poly (T := T) (X := X) (j := j) hn hδ hT hj hX fg inj
  let E := Γ.all fun i => Fin (δ i) → Fin (n i) → ℚ
  have point : Poly E fun u => u.2.1 := Poly.var
  have coord : Poly E fun u => u.2.1 (j u.1) := point.app hj.weaken
  let M i := periodPrefixMultiple (T i) (X i) (j i)
  let proj (i : Γ.ι) : (Fin (δ i) → Fin (n i) → ℚ) →ₗ[ℤ] (Fin (n i) → ℚ) := LinearMap.proj (j i)
  let rhs (i : Γ.ι) (_ : Fin (n i)) : ℚ := -1
  have hRhs : Poly Γ rhs := Poly.fun_const en (Poly.const (-1 : ℚ))
  exact Poly.zSolve (Γ := Γ) (M := fun i => Fin (δ i) → Fin (n i) → ℚ)
    (M' := fun i => Fin (n i) → ℚ) (X := M) (f := proj) (b := rhs) hM coord hRhs zz zero

end PrimeFiltration.OneField
