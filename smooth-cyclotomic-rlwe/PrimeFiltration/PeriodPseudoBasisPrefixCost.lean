import PrimeFiltration.PeriodPseudoBasisPrefix

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

set_option maxHeartbeats 1500000 in
theorem periodPrefix_poly {Γ : Ctx} {n δ k : Γ.ι → ℕ}
    {X : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hk : Poly Γ k) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG) : Poly Γ fun i => periodPrefix (X i) (k i) := by
  let ed := PolyEnum.fin hδ
  let z : Poly Γ fun i => (0 : Fin (n i) → ℚ) := Poly.fun_const (PolyEnum.fin hn) (Poly.const 0)
  have zz : Poly Γ fun i => (0 : Fin (δ i) → Fin (n i) → ℚ) := Poly.fun_const ed z
  refine Poly.zinf_ker zz hX ?_ fg zz
  apply Poly.lam ed.weaken
  let E := (Γ.all fun i => Fin (δ i) → Fin (n i) → ℚ).all fun u => Fin (δ u.1)
  have ix : Poly E fun u => u.2.1 := Poly.var
  have value : Poly E fun u => u.1.2.1 u.2.1 := Poly.var.weaken.app ix
  have test : Poly E fun u => k u.1.1 ≤ u.2.1.val := hk.weaken.weaken.nat_le ix.fin_val
  exact (Poly.ite test value.weakenSub z.weaken.weaken.weakenSub).congr fun j => by
      unfold periodPrefixProjection
      rw [LinearMap.pi_apply]
      split_ifs <;> rfl

set_option maxHeartbeats 1500000 in
theorem periodPrefixIdealWritten_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {X : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)} {j : ∀ i, Fin (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hj : Poly Γ j) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG) :
    Poly Γ fun i => (periodPrefix (X i) ((j i).val+1)).map (LinearMap.proj (j i)) := by
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hδ
  have z : Poly Γ fun i => (0 : Fin (n i) → ℚ) := Poly.fun_const en (Poly.const 0)
  have zz : Poly Γ fun i => (0 : Fin (δ i) → Fin (n i) → ℚ) := Poly.fun_const ed z
  let Z i := periodPrefix (X i) ((j i).val+1)
  have hz : Poly Γ Z := periodPrefix_poly (k := fun i => (j i).val+1)
    hn hδ (hj.fin_val.nat_add (Poly.const 1)) hX fg
  let E := Γ.all fun i => Fin (δ i) → Fin (n i) → ℚ
  have point : Poly E fun u => u.2.1 := Poly.var
  have coord : Poly E fun u => u.2.1 (j u.1) := point.app hj.weaken
  have fgz (i : Γ.ι) : (Z i).FG := (fg i).of_le inf_le_left
  exact Poly.zmap (X := Z) (f := fun i => LinearMap.proj (j i)) z hz coord fgz zz

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- A generator of a nonzero decoded ideal makes the written pairing injective. -/
theorem periodIdealPairing_injective (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (b : Fin n → Fin n → ℚ) {I : FractionalIdealOf F} (nz : I ≠ 0)
    (span : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (b j)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    Function.Injective (periodIdealPairing T b) := by
  intro T
  have nonzero : ∃ j, θ.equivFun.symm (b j) ≠ 0 := by
    by_contra! h
    apply nz
    apply FractionalIdeal.coeToSubmodule_injective
    have hb : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (b j)) = ⊥ :=
      Submodule.span_eq_bot.2 (by rintro _ ⟨j,rfl⟩; exact h j)
    ext y
    change y ∈ (I : Submodule (𝓞 F) F).restrictScalars ℤ ↔
      y ∈ ((0 : FractionalIdealOf F) : Submodule (𝓞 F) F)
    rw [← span, hb, FractionalIdeal.coe_zero]
    rfl
  obtain ⟨j,hj⟩ := nonzero
  intro x y eq
  apply θ.equivFun.symm.injective
  apply mul_left_cancel₀ hj
  have e := congrArg θ.equivFun.symm (congrFun eq j)
  change θ.equivFun.symm (periodProduct T (b j) x) = θ.equivFun.symm (periodProduct T (b j) y) at e
  dsimp only [T] at e
  simpa only [decode_periodProduct hz pres size] using e

end PrimeFiltration.OneField
