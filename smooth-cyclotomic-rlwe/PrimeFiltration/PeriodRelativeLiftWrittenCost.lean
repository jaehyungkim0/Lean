import PrimeFiltration.PeriodRelativeLiftWritten

namespace PrimeFiltration.OneField

open QL Matrix
open scoped PRing

theorem periodWrittenBilinear_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {H : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (Fin (n i) → ℚ)}
    {x y : ∀ i, Fin (δ i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hT : Poly Γ T) (hH : Poly Γ H) (hx : Poly Γ x) (hy : Poly Γ y) :
    Poly Γ fun i => periodWrittenBilinear (T i) (H i) (x i) (y i) := by
  let ed := PolyEnum.fin hδ
  unfold periodWrittenBilinear
  apply Poly.lam (PolyEnum.fin hn)
  simp only [Finset.sum_apply]
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ ed.weaken)
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ ed.weaken.weaken)
  exact (periodProduct_poly hT.weaken.weaken.weaken (hx.weaken.weaken.weaken.app Poly.var.weaken)
    (periodProduct_poly hT.weaken.weaken.weaken ((hH.weaken.weaken.weaken.app Poly.var.weaken).app Poly.var)
      (hy.weaken.weaken.weaken.app Poly.var))).app Poly.var.weaken.weaken

theorem periodClearedDualRow_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {counts : ∀ i, Fin (n i) → ℕ} {j : ∀ i, Fin (n i)}
    (hn : PolyU Γ n) (hc : Poly Γ counts) (hj : Poly Γ j) :
    Poly Γ fun i => periodClearedDualRow (counts i) (j i) := by
  let en := PolyEnum.fin hn
  have unit := Poly.pi_single en hj (Poly.const (1 : ℚ)) (Poly.const (0 : ℚ))
  apply Poly.lam en
  exact (unit.weaken.app Poly.var).rat_add (hc.weaken.app hj.weaken).rat_natCast

/-- The doubled trace-dual lift uses polynomial work on the written frame
and field entries, with the three dimensions supplied in unary. -/
theorem periodRelativeLiftWritten_poly {Γ : Ctx} {n m d : Γ.ι → ℕ}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {U : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ}
    {P : ∀ i, Matrix (Fin (d i*n i)) (Fin (m i)) ℚ}
    {counts : ∀ i, Fin (m i) → ℕ}
    {H : ∀ i, Matrix (Fin (2*d i)) (Fin (2*d i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d) (hT : Poly Γ T)
    (hU : Poly Γ U) (hE : Poly Γ E) (hP : Poly Γ P) (hc : Poly Γ counts)
    (hH : Poly Γ H) :
    Poly Γ fun i => periodRelativeLiftWritten (T i) (U i) (E i) (P i) (counts i) (H i) := by
  let e₂ : PolyEnum Γ (fun _ => Fin 2) := PolyEnum.const
  let em := PolyEnum.fin hm
  apply Poly.lam e₂
  apply Poly.lam e₂.weaken
  apply Poly.lam em.weaken.weaken
  unfold periodRelativeLiftWritten
  simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  apply (Poly.const (2 : ℚ)).rat_mul
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ em.weaken.weaken.weaken)
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ em.weaken.weaken.weaken.weaken)
  let Δ₁ := Γ.all fun _ => Fin 2
  let Δ₂ := Δ₁.all fun _ => Fin 2
  let Δ₃ := Δ₂.all fun i => Fin (m i.1.1)
  let Δ₄ := Δ₃.ext (fun i => Fin (m i.1.1.1)) fun _ j => j ∈ Finset.univ
  let Δ := Δ₄.ext (fun i => Fin (m i.1.1.1.1)) fun _ j => j ∈ Finset.univ
  let root (i : Δ.ι) := i.1.1.1.1.1
  have tab : Poly Δ (fun i => T (root i)) := hT.weaken.weaken.weaken.weaken.weaken
  have hp : Poly Δ (fun i => P (root i)) := hP.weaken.weaken.weaken.weaken.weaken
  have hm' : PolyU Δ (fun i => m (root i)) := hm.weaken.weaken.weaken.weaken.weaken
  have hd' : PolyU Δ (fun i => d (root i)) := hd.weaken.weaken.weaken.weaken.weaken
  have hn' : PolyU Δ (fun i => n (root i)) := hn.weaken.weaken.weaken.weaken.weaken
  have ec : Poly Δ (fun i => counts (root i)) := hc.weaken.weaken.weaken.weaken.weaken
  let en := PolyEnum.fin hm'
  let er : PolyEnum Δ (fun _ => Fin 2) := PolyEnum.const
  have a : Poly Δ (fun i => i.1.1.1.1.2.1) := Poly.var.weaken.weaken.weaken.weaken
  have c : Poly Δ (fun i => i.1.1.1.2.1) := Poly.var.weaken.weaken.weaken
  have row : Poly Δ (fun i => i.1.2.1) := Poly.var.weaken
  have col : Poly Δ (fun i => i.2.1) := Poly.var
  have x := periodClearedDualRow_poly hm' ec row
  have y := periodClearedDualRow_poly hm' ec col
  have z : Poly Δ (fun i => fun _ : Fin (m (root i)) => (0 : ℚ)) := Poly.lam en (Poly.const (0 : ℚ))
  have lowX := periodRelativePlaneWrite_poly hd' hn' hp
    (Poly.pi_single er a x z)
  have lowY := periodRelativePlaneWrite_poly hd' hn' hp
    (Poly.pi_single er c y z)
  have bil := periodWrittenBilinear_poly hn' ((Poly.un_const 2).un_mul hd')
    hU.weaken.weaken.weaken.weaken.weaken hH.weaken.weaken.weaken.weaken.weaken lowX lowY
  have incl := Poly.mulVec (Poly.const (1 : ℚ)) hE.weaken.weaken.weaken.weaken.weaken bil
  have left := Poly.pi_single en row (Poly.const (1 : ℚ)) (Poly.const (0 : ℚ))
  have right := Poly.pi_single en col (Poly.const (1 : ℚ)) (Poly.const (0 : ℚ))
  exact (periodProduct_poly tab left (periodProduct_poly tab right incl)).app Poly.var.weaken.weaken

end PrimeFiltration.OneField
