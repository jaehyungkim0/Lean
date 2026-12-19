import PrimeFiltration.PeriodImprovementFlagCoordinates
import PrimeFiltration.PeriodFilteredRoundingMapsCost

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Maps QL.Weyl Matrix

set_option maxHeartbeats 1600000 in
/-- Compute the selected coordinate through the small flag basis.
The full matrix on unrestricted tableaux is never enumerated. -/
theorem writtenFlagCoordinate_poly {Γ : Ctx} {n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    (flags : Flags Γ ν) (hn : PolyU Γ n)
    {y : ∀ i, Fin (Enumeration.card (SST (ν i))) → Fin (n i) → ℚ}
    {a : ∀ i, Tab (ν i)} (hy : Poly Γ y) (ha : Poly Γ a) :
    Poly Γ fun i => writtenFlagCoordinate (Enumeration.equiv (SST (ν i))) (y i) (a i) := by
  let h := flags.flagged
  let I i := SST (ν i)
  let R i := Fin (Enumeration.card (I i))
  let Δ := Γ.all R
  let Ω' := Δ.ext (fun u => I u.1) fun _ k => k ∈ Finset.univ
  have er : PolyEnum Γ R := PolyEnum.fin h.enum.enumCard
  have coordinate : Poly Δ fun i => Enumeration.equiv (I i.1) i.2.1 := periodEnumerationIndex_poly h.enum
  have k : Poly Ω' fun i => i.2.1 := Poly.var
  have gAt := h.weaken.weaken.gam (Poly.const (1 : ℚ)) k
  have word := flags.weaken.weaken.wordVal (Poly.const (1 : ℚ)) gAt.poly ha.weaken.weaken
  have inv := (h.flagInv (Poly.const (1 : ℚ))).poly
  have sum : Poly Δ fun i => ∑ k : I i.1,
      Weyl.flagInv (ν i.1) ℚ k (Enumeration.equiv (I i.1) i.2.1) *
        wordVal (ν i.1).len (Weyl.gam (ν i.1) ℚ k) (a i.1) := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ h.enum.weaken)
    exact ((inv.weaken.weaken.app k).app coordinate.weaken).rat_mul word
  have row : Poly Γ fun i (q : R i) => yM (ν i) ℚ (a i) (Enumeration.equiv (I i) q) := by
    apply Poly.lam er
    apply sum.congr
    intro w
    let q := Enumeration.equiv (I w.1) w.2.1
    have eq := Weyl.coord_eq_flagInv (R := ℚ) (ν := ν w.1)
      (Pi.single q 1) (a w.1)
    rw [mulVec_single_one, mulVec_single_one] at eq
    exact eq.symm
  have mat : Poly Γ fun i => (Matrix.of fun (_ : Unit) (q : R i) =>
      yM (ν i) ℚ (a i) (Enumeration.equiv (I i) q)) := Poly.lam PolyEnum.const row.weaken
  exact (periodRatLinear_poly hn PolyEnum.const er mat hy).app (Poly.const ())

end PrimeFiltration.OneField
