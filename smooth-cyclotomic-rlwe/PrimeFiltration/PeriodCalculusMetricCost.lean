import PrimeFiltration.PeriodCalculusMapsCost
import PrimeFiltration.PeriodCalculusMetric

namespace PrimeFiltration.OneField
open QL QL.Shape QL.Weyl Matrix

set_option maxHeartbeats 1100000 in
/-- Compute the intrinsic rectangular metric from the written Gram matrix.
The minor size is fixed in this polynomial bound. -/
theorem writtenRectangularMetric_poly {Γ : Ctx} {n δ m : Γ.ι → ℕ} {g : ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {G : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (Fin (n i) → ℚ)}
    (hg : ∀ i, g ≤ δ i) (hn : PolyEnum Γ fun i => Fin (n i)) (hδ : PolyU Γ δ)
    (hm : PolyU Γ m) (roomBound : PBd Γ fun i => room (δ i) (m i))
    (hT : Poly Γ T) (hG : Poly Γ G) :
    Poly Γ fun i => writtenRectangularMetric (T i) (G i) (hg i)
      (Enumeration.equiv (SST (m i • ω (δ i) g))) := by
  let frame := (Flags.power hδ (Poly.const g) hm.toPoly roomBound fun _ => le_rfl).flagged
  let er := PolyEnum.fin frame.enum.enumCard
  let ed := PolyEnum.fin hδ
  let eg := PolyEnum.const (Γ := Γ) (ι := Fin g)
  let label (i : Γ.ι) := ⇑(Enumeration.equiv (SST (m i • ω (δ i) g)))
  have enumerated := periodEnumerationIndex_poly frame.enum
  have hinv := Poly.submatrix (e := label) (e' := label) er er frame.inv.poly enumerated enumerated
  let Δ := Γ.all fun i => Fin (Enumeration.card (SST (m i • ω (δ i) g)))
  have hflag : Poly Δ fun q => gam (m q.1 • ω (δ q.1) g) ℚ (label q.1 q.2.1) :=
    frame.γ.weaken.app enumerated
  have hcast : Poly (Δ.all fun _ => Fin g) fun p => p.2.1.castLE (hg p.1.1) :=
    Poly.var.fin_castLE
  have flags := Poly.submatrix (Γ := Δ) (e := fun _ => id)
    (e' := fun q => Fin.castLE (hg q.1)) ed.weaken eg.weaken hflag Poly.var hcast
  exact periodRectangularMetric_poly hn ed er hm hT hG (Poly.lam er flags) hinv

end PrimeFiltration.OneField
