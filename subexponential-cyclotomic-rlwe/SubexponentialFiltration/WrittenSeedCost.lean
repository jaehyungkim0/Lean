import SubexponentialFiltration.WrittenSeed
import SubexponentialFiltration.BinaryProductsCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField Matrix

set_option maxHeartbeats 1600000 in
theorem writtenPlaneSeed_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {x : ∀ i, WrittenLattice (n i) 2} {H : ∀ i, WrittenCovariance (n := n i) (r := 2)} {s : Γ.ι → ℚ}
    (hn : PolyU Γ n) (hx : Poly Γ x) (hH : Poly Γ H) (hs : Poly Γ s) :
    Poly Γ fun i => writtenPlaneSeed (x i) (H i) (s i) := by
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let size (i : Γ.ι) := writtenShapeRank firstShape
  let dim : PolyU Γ size := Poly.un_const _
  let er := PolyEnum.fin dim
  let Δ := Γ.all fun _ => Fin (writtenShapeRank firstShape)
  have index : Poly Δ fun i => firstShapeIndex i.2.1 := by
    let f := firstShapeIndex
    let hr : PolyEnum Γ (fun _ => Fin (writtenShapeRank firstShape)) := er
    have values : Poly Γ (fun _ => List.ofFn f) := QL.Poly.const _
    have arg : Poly Δ (fun i => i.2.1) := Poly.var
    exact (Poly.list_getElem values.weaken arg.fin_val (h := fun i => by simp)).congr
      (fun i => List.getElem_ofFn (by simp))
  have h1 := Poly.submatrix (e := fun _ => firstShapeIndex) (e' := fun _ => firstShapeIndex) er er hH index index
  have hm := Poly.submatrix (e := fun _ => firstShapeIndex) (e' := fun _ => firstShapeIndex) er er hx.snd index index
  have hx2 := periodRationalFormScale_poly hn dim hm hs
  have raw : Poly Γ (fun i => ((H i).submatrix firstShapeIndex firstShapeIndex,
      s i • (x i).2.submatrix firstShapeIndex firstShapeIndex,s i) :
      ∀ i, NormalizedRow (n i) firstShape) := h1.mk (hx2.mk hs)
  have transport {ν κ : Shape 2} (e : ν = κ) {a : ∀ i, NormalizedRow (n i) ν}
      (ha : Poly Γ a) : Poly Γ fun i => cast (congrArg (NormalizedRow (n i)) e) (a i) := by
    cases e
    exact ha
  exact transport (one_smul ℕ (ω 2 1)).symm raw

end SubexponentialFiltration
