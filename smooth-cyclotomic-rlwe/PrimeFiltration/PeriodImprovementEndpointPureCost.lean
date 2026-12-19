import PrimeFiltration.PeriodImprovementEndpointPure
import QL.P01.Maps.Text

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix

set_option maxHeartbeats 1700000 in
theorem writtenEndpointPure_poly {Γ : Ctx} {n δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i))
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {y : ∀ i, Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))) → Fin (n i) → ℚ}
    (hT : Poly Γ T) (hy : Poly Γ y) :
    Poly Γ fun i => writtenEndpointPure (hg := hg i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (T i) (y i) := by
  let α i := AlphaEven (hg i) (2*j i)
  let Δ := Γ.all α
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have idx : PolyEnum Γ α := PolyEnum.alphaEven (hg := hg) hδ hg' hm roomBound
  let fam := Maps.Family.alpha (hg := hg) hδ hg' hm roomBound
  let sub : Δ.Le (Γ.all fun i => Alpha (hg i) (2*j i)) (fun p => ⟨p.1,p.2.1.1,trivial⟩) :=
    Ctx.Le.even
  have hr := fam.base.enum.enumCard
  have hu := (fam.shape.le sub).enum.enumCard
  have wr : PolyU Δ fun a => Enumeration.card (SST ((2*j a.1) • ω (δ a.1) (g a.1))) := hr.weaken
  let er := PolyEnum.fin wr
  let eu := PolyEnum.fin hu
  have maps := (numberedTableauRoundingMatrices_poly hg hδ hg' hj roomBound).fst
  have tensor := writtenEndpointTensor_poly hr hT hy
  have val := periodRatLinear_poly hn.weaken eu (er.prod er) maps tensor.weaken
  have zero : Poly Δ fun a => (0 : Fin (Enumeration.card (SST a.2.1.1.nu)) → Fin (n a.1) → ℚ) :=
    Poly.lam eu (Poly.lam (PolyEnum.fin hn).weaken.weaken (Poly.const 0))
  have top : Poly Γ fun i => (⊥ : α i) := Poly.alphaEven_bot hδ
  have current : Poly Δ fun i => i.2.1 := Poly.var
  exact Poly.forall_enum idx ((current.ne top.weaken).imp ((val.eq zero).le Ctx.Le.refl.sub))

end PrimeFiltration.OneField
