/- The indexing argument is adapted from Anthropic, PBC, QL.P01.Counts.Steps.Descent.
   Released under the Apache 2.0 license. -/
import PrimeFiltration.PeriodSchedulerPieces
import QL.P01.Counts.Steps.Descent

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField

/-- Reindex the nonempty child table and supply a zero at the unused
empty partition. The partition encodings agree on the nonempty branch. -/
theorem periodSchedulerPieces_poly {Γ : Ctx} {n δ g j : Γ.ι → ℕ}
    {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}
    {children : ∀ i (a : Pset (δ i) (g i) (j i)), WrittenNormalizedMajorant
      (n i) (writtenShapeRank (nuOf (g i) (2*j i) a.1))}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (hRoom : PBd Γ fun i => room (δ i) (2*(2*j i))) (hchildren : Poly Γ children) :
    Poly Γ fun i a => periodSchedulerPieces (hg i) (children i) a := by
  let α i := AlphaEven (hg i) (2*j i)
  let Δ := Γ.all α
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hα : Poly Δ fun u => u.2.1 := Poly.var
  let enum := Idx.alphaEven (hg := hg) hδ hg' hm hRoom
  have frame := Flags.nu hg'.weaken hm.weaken hRoom.weaken hα.val
  let er := PolyEnum.fin frame.enum.enumCard
  let en : PolyEnum Δ (fun u => Fin (n u.1)) := PolyEnum.fin hn.weaken
  have zero := Poly.fun_const er (Poly.fun_const er (Poly.fun_const en (Poly.const (0 : ℚ))))
  exact enum.lam (Poly.dite (hα.eq (Poly.alphaEven_bot hδ.weaken))
    (zero.mk (zero.mk (Poly.const (0 : ℚ)))).weakenSub
    (hchildren.weaken.weakenSub.app hα.weakenSub))

end PrimeFiltration.OneField
