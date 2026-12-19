import PrimeFiltration.PeriodFlagBlocks

namespace PrimeFiltration.OneField
open QL QL.Shape Matrix

set_option maxHeartbeats 1000000 in
theorem flagBlockMatrix_poly_of_one {Γ : Ctx} {n d : Γ.ι → ℕ}
    {one : ∀ i, Fin (n i) → ℚ} {ν : ∀ i, Shape (d i)} {B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (Fin (n i) → ℚ)}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hd : PolyU Γ d) (hν : Poly Γ ν)
    (hCols : PolyU Γ fun i => (ν i).cols) (hOne : Poly Γ one) (hB : Poly Γ B) :
    Poly Γ fun i => flagBlockMatrix (one i) (ν i) (B i) := by
  let a i := d i*(ν i).cols
  let e := PolyEnum.fin (hd.un_mul hCols)
  apply Poly.lam e
  apply Poly.lam e.weaken
  let Δ := (Γ.all fun i => Fin (a i)).all fun p => Fin (a p.1)
  have q₁ : Poly Δ fun p => p.1.2.1 := Poly.var.weaken
  have q₂ : Poly Δ fun p => p.2.1 := Poly.var
  have pair₁ := hCols.toPoly.weaken.weaken.fin_prodEquiv_symm q₁
  have pair₂ := hCols.toPoly.weaken.weaken.fin_prodEquiv_symm q₂
  have reverse := hCols.toPoly.weaken.weaken.fin_rev pair₁.snd
  have height := (hν.weaken.weaken.shape_colLen reverse.fin_val).toPoly
  have diag := pair₁.fst.eq pair₂.fst
  have block := pair₁.snd.eq pair₂.snd
  have inside := (pair₁.fst.fin_val.nat_lt height).and' (pair₂.fst.fin_val.nat_lt height)
  have zero : Poly Δ fun p (_ : Fin (n p.1.1)) => (0 : ℚ) :=
    Poly.lam (Γ := Δ) hn.weaken.weaken (Poly.const (0 : ℚ))
  have unit : Poly Δ fun p => one p.1.1 := hOne.weaken.weaken
  have v := (hB.weaken.weaken.app pair₁.fst).app pair₂.fst
  have cond := Poly.ite' block (Poly.ite' inside v (Poly.ite' diag unit zero)) zero
  refine cond.congr fun i => ?_
  simp only [flagBlockMatrix, Matrix.submatrix_apply, blockDiagonal_apply, paddedLeadingMinor, Shape.len]
  split_ifs <;> rfl

theorem flagBlockMatrix_poly {Γ : Ctx} {n d : Γ.ι → ℕ}
    {ν : ∀ i, Shape (d i)} {B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (Fin (n i) → ℚ)}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hd : PolyU Γ d) (hν : Poly Γ ν)
    (hCols : PolyU Γ fun i => (ν i).cols) (hB : Poly Γ B) :
    Poly Γ fun i => flagBlockMatrix (fun _ => -1) (ν i) (B i) := by
  exact flagBlockMatrix_poly_of_one hn hd hν hCols (Poly.lam hn (Poly.const (-1 : ℚ))) hB

end PrimeFiltration.OneField
