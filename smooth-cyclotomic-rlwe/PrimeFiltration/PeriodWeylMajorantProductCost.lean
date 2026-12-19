import PrimeFiltration.PeriodWeylMajorantProduct
import PrimeFiltration.PeriodWeylFormProductCost

namespace PrimeFiltration.OneField

open QL QL.Shape

set_option maxHeartbeats 1400000 in
theorem writtenWeylMajorantProduct_poly {Γ : Ctx} {n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {l : ∀ i, List (WrittenWeylMajorant (n i) (δ i))}
    (hn : PolyU Γ n) (hT : Poly Γ table) (hν : Poly Γ ν) (hl : Poly Γ l)
    (roomBound : PBd Γ fun i => room (δ i) (ν i).cols)
    (cols : ∀ i a, a ∈ l i → a.1.cols ≤ (ν i).cols) :
    Poly Γ fun i => writtenWeylMajorantProduct (table i) (ν i) (l i) := by
  let Δ := Γ.ext (fun i => WrittenWeylMajorant (n i) (δ i)) fun i a => a ∈ l i
  let φ (i : Γ.ι) (a : WrittenWeylMajorant (n i) (δ i)) : WrittenWeylForm (n i) (δ i) := ⟨a.1,a.2.1⟩
  let G (i : Γ.ι) (a : WrittenWeylMajorant (n i) (δ i)) : WrittenWeylForm (n i) (δ i) := ⟨a.1,a.2.2.1⟩
  have a : Poly Δ fun q => q.2.1 := Poly.var
  let τ (q : Δ.ι) (ν : Shape (δ q.1)) := WrittenCovariance (n := n q.1) (r := writtenShapeRank ν)
  have mat : Poly Δ fun q => q.2.1.2 := a.sigma_snd
  have hφ : Poly Δ fun q => φ q.1 q.2.1 := Poly.sigma_mk (τ := τ) a.sigma_fst mat.fst
  have hG : Poly Δ fun q => G q.1 q.2.1 := Poly.sigma_mk (τ := τ) a.sigma_fst mat.snd.fst
  have hφList : Poly Γ fun i => (l i).map (φ i) := hl.list_map (f := φ) hφ
  have hGList : Poly Γ fun i => (l i).map (G i) := hl.list_map (f := G) hG
  have allCols (f : ∀ i, WrittenWeylMajorant (n i) (δ i) → WrittenWeylForm (n i) (δ i))
      (shape : ∀ i a, (f i a).1 = a.1) (i) (a) (ha : a ∈ (l i).map (f i)) :
      a.1.cols ≤ (ν i).cols := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    rw [shape]
    exact cols i x hx
  have left := writtenWeylFormProduct_poly hn hT hν hφList roomBound (allCols φ fun _ _ => rfl)
  have right := writtenWeylFormProduct_poly hn hT hν hGList roomBound (allCols G fun _ _ => rfl)
  have scales := hl.list_map (f := fun _ a => a.2.2.2) mat.snd.snd
  exact left.mk (right.mk (Poly.list_prod (Poly.const (1 : ℚ)) scales))

end PrimeFiltration.OneField
