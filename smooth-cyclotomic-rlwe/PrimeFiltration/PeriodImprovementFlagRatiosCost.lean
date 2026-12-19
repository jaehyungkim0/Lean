import PrimeFiltration.PeriodImprovementFlagCoordinatesCost
import QL.P01.Maps.Time

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Maps QL.Weyl Matrix

variable {Γ : Ctx} {n δ g m : Γ.ι → ℕ}

private theorem writtenFlagLastTab_poly (flags : Flags Γ fun i => m i • ω (δ i) (g i))
    (hm : Poly Γ m) {S₀ S : ∀ i, IndexSubset (δ i) (g i)} (h₀ : Poly Γ S₀) (hS : Poly Γ S) :
    Poly Γ fun i => lastTab (m i) (S₀ i) (S i) :=
  Poly.lam flags.top.val.enum_of_fun (by poly [lastTab])

set_option maxHeartbeats 1300000 in
theorem writtenFlagFirstColumn_poly (flags : Flags Γ fun i => m i • ω (δ i) (g i))
    (le : ∀ i, g i ≤ δ i) (hn : PolyU Γ n) (hm : Poly Γ m) (hg : Poly Γ g)
    {y : ∀ i, Fin (Enumeration.card (SST (m i • ω (δ i) (g i)))) → Fin (n i) → ℚ}
    (hy : Poly Γ y) :
    Poly Γ fun i => writtenFlagFirstColumn (le i) (Enumeration.equiv (SST (m i • ω (δ i) (g i)))) (y i) := by
  classical
  let Δ := Γ.all fun i => IndexSubset (δ i) (g i)
  have S : Poly Δ fun i => i.2.1 := Poly.var
  have tab := writtenFlagLastTab_poly flags.weaken hm.weaken S S
  have coord := writtenFlagCoordinate_poly flags.weaken hn.weaken hy.weaken tab
  have zero : Poly Δ fun i => (0 : Fin (n i.1) → ℚ) :=
    Poly.lam (PolyEnum.fin hn).weaken (Poly.const 0)
  let pred i (S : IndexSubset (δ i) (g i)) := decide
    (writtenFlagCoordinate (Enumeration.equiv (SST (m i • ω (δ i) (g i)))) (y i) (lastTab (m i) S S) ≠ 0)
  have test : Poly Δ fun i => pred i.1 i.2.1 := (coord.ne zero).decide
  exact ((flags.col hg).enum.list_find? (q := pred)
    (test.le (Ctx.Le.extMono (fun _ _ _ => trivial)))).option_getD (Poly.col_head (h := le) flags.rank hg)

set_option maxHeartbeats 1300000 in
theorem writtenFlagRatios_poly (flags : Flags Γ fun i => m i • ω (δ i) (g i))
    (le : ∀ i, g i ≤ δ i) (hn : PolyU Γ n) (hm : Poly Γ m) (hg : Poly Γ g)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {y : ∀ i, Fin (Enumeration.card (SST (m i • ω (δ i) (g i)))) → Fin (n i) → ℚ}
    (hT : Poly Γ T) (hy : Poly Γ y) :
    Poly Γ fun i => writtenFlagRatios (le i) (T i) (Enumeration.equiv (SST (m i • ω (δ i) (g i)))) (y i) := by
  let Δ := Γ.all fun i => IndexSubset (δ i) (g i)
  have S : Poly Δ fun i => i.2.1 := Poly.var
  have pivot := writtenFlagFirstColumn_poly flags le hn hm hg hy
  have top := writtenFlagCoordinate_poly flags hn hy (writtenFlagLastTab_poly flags hm pivot pivot)
  have below := writtenFlagCoordinate_poly flags.weaken hn.weaken hy.weaken
    (writtenFlagLastTab_poly flags.weaken hm.weaken pivot.weaken S)
  exact Poly.lam (flags.col hg).enum
    (periodProduct_poly hT.weaken (periodInverse_poly hT top).weaken below)

end PrimeFiltration.OneField
