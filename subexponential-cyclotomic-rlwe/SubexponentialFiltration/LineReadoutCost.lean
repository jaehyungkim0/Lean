import SubexponentialFiltration.PivotReconstructionCost
import SubexponentialFiltration.WrittenLineRecovery
import SubexponentialFiltration.ChartArithmeticCost
import PrimeFiltration.TablePlaneAccept

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix

theorem writtenLineVector_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {x : ∀ i, WrittenLattice (n i) 2} {row : ∀ i, Fin (2*n i) → ℚ}
    (hn : PolyU Γ n) (hx : Poly Γ x) (hr : Poly Γ row) :
    Poly Γ fun i => writtenLineVector (x i) (row i) := by
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let er := PolyEnum.fin two
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin (two.un_mul hn)
  let Δ := Γ.all (fun _ => Fin 2)
  let Ω := Δ.all (fun i => Fin (n i.1))
  let Ξ := Ω.ext (fun i => Fin (2*n i.1.1)) (fun _ a => a ∈ Finset.univ)
  have a : Poly Ξ (fun i => i.2.1) := Poly.var
  have b : Poly Δ (fun i => i.2.1) := Poly.var
  have c : Poly Ω (fun i => i.2.1) := Poly.var
  have value := (((periodParentRows_poly hn two hx).weaken.weaken.weaken.app a).app b.weaken.weaken).app c.weaken
  have scale : Poly Ξ (fun i => row i.1.1.1 i.2.1) := hr.weaken.weaken.weaken.app a
  refine Poly.lam er (Poly.lam en.weaken ?_)
  let addend (i : Ω.ι) (h : Fin (2*n i.1.1)) :=
    row i.1.1 h * periodParentRows (x i.1.1) h i.1.2.1 i.2.1
  have sum := Poly.finset_sum (Γ := Ω) (f := addend) (QL.Poly.const (1:ℚ))
    (Poly.finset_univ ed.weaken.weaken) (scale.rat_mul value)
  exact sum.congr (fun i => by simp only [addend,writtenLineVector,Finset.sum_apply,Pi.smul_apply,smul_eq_mul])

theorem checkedLineFromRows_poly {Γ : Ctx} {n u : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ} {w : ∀ i, WrittenShearQuery (n i)}
    {x : ∀ i, WrittenLattice (n i) 2} {B : ∀ i, Matrix (Fin (u i)) (Fin (2*n i)) ℚ}
    (hn : PolyU Γ n) (hu : PolyU Γ u) (hT : Poly Γ T) (ho : Poly Γ one)
    (hw : Poly Γ w) (hx : Poly Γ x) (hB : Poly Γ B) :
    Poly Γ fun i => checkedLineFromRows (T i) (one i) (w i) (x i) (B i) := by
  let v (i : Γ.ι) (a : Fin (u i)) := writtenLineVector (x i) (B i a)
  let Δ := Γ.all (fun i => Fin (u i))
  have idx : Poly Δ (fun i => i.2.1) := Poly.var
  have r : Poly Δ (fun i => (B i.1).row i.2.1) := hB.rows.weaken.app idx
  have vec : Poly Γ (fun i => v i) := Poly.lam (PolyEnum.fin hu) (writtenLineVector_poly hn.weaken hx.weaken r)
  let l (i : Γ.ι) := List.ofFn (v i)
  have hl : Poly Γ l := vec.ofFn_fun
  let L := Γ.ext (fun i => Fin 2 → Fin (n i) → ℚ) (fun i a => a ∈ l i)
  have a : Poly L (fun i => i.2.1) := Poly.var
  have zero : Poly Γ (fun i => (0 : Fin (n i) → ℚ)) :=
    Poly.fun_const (PolyEnum.fin hn) (QL.Poly.const (0:ℚ))
  have found := hl.list_find? (q := fun _ a => decide (a 1 ≠ 0))
    ((a.app (QL.Poly.const (1:Fin 2))).ne zero.weaken).decide
  unfold checkedLineFromRows
  refine found.option_bind ?_
  let S := Γ.ext (fun i => Fin 2 → Fin (n i) → ℚ) (fun i a =>
    ((l i).find? (fun a => decide (a 1 ≠ 0))) = some a)
  have foundVec : Poly S (fun i => i.2.1) := Poly.var
  let z := periodProduct_poly hT.weaken (foundVec.app (QL.Poly.const (0:Fin 2)))
    (tableScalarInverse_poly hn.weaken hT.weaken (foundVec.app (QL.Poly.const (1:Fin 2))))
  exact Poly.ite' (tablePlaneLineAccept_poly hn.weaken hT.weaken ho.weaken hw.weaken z) z.some Poly.none

theorem recoverWrittenLineRows_poly {Γ : Ctx} {n m p : Γ.ι → ℕ} [∀ i, Fact (p i).Prime]
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {x : ∀ i, WrittenLattice (n i+1) 2}
    {Y : ∀ i, Submodule ℤ (Fin 2 → Fin (n i+1) → ℚ)}
    (hn : PolyU Γ n) (hm : Poly Γ m) (hp : Poly Γ p) (hT : Poly Γ T) (hx : Poly Γ x)
    (hY : Poly Γ Y) :
    Poly Γ fun i => recoverWrittenLineRows (m i) (p i) (T i) (x i) (Y i) := by
  let hH := writtenMinorHeight_poly hn.un_succ hm hT hx
  let hd := ((Poly.un_const 2).un_mul hn).un_succ
  have lift := writtenIntegralCoordinates_poly hn.un_succ hx hY
  exact recoverIntegralLine_poly hn.un_succ hd hp
    (hp.nat_pow (reconstructionDepth_poly hH).un_succ) hH lift

end SubexponentialFiltration
