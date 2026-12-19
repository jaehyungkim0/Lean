import PrimeFiltration.PeriodCalculusMapsCost

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Weyl QL.Maps Matrix

variable {δ g j r u : ℕ}

/-- The inclusion of the upper Weyl lattice into the tensor square of the
lower one, written on the two numbered tableau sets. -/
noncomputable def writtenTableauInclusion (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g)) : Matrix (Fin u × Fin u) (Fin r) ℚ :=
  ((incl δ g j).map (Int.cast : ℤ → ℚ)).submatrix (Prod.map f f) e

private noncomputable def writtenInclusionFlagValues (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g)) : Matrix (Fin u) (Fin r) ℚ :=
  fun a b => ssVal _ (gam ((2*j) • ω δ g) ℚ (e b)) (f a)

private theorem writtenTableauInclusion_eq_flags (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g)) :
    writtenTableauInclusion e f = (Matrix.of fun (a : Fin u × Fin u) (k : Fin r) =>
      writtenInclusionFlagValues e f a.1 k * writtenInclusionFlagValues e f a.2 k) * ((flagY ((2*j) • ω δ g))⁻¹).submatrix e e := by
  let H : Matrix (SST (j • ω δ g) × SST (j • ω δ g)) (SST ((2*j) • ω δ g)) ℚ :=
    (incl δ g j).map Int.cast
  have expand := eq_mul_flagInv H
  apply Matrix.ext
  intro a b
  have lift := congrFun₂ expand (Prod.map f f a) (e b)
  rw [Matrix.mul_apply, ← e.sum_comp] at lift
  change H (Prod.map f f a) (e b) = _
  rw [Matrix.mul_apply, lift]
  refine Finset.sum_congr rfl fun k _ => ?_
  have atFlag := congrFun (incl_mulVec_ssVal (two_mul_smul j (ω δ g))
    (gam ((2*j) • ω δ g) ℚ (e k))) (Prod.map f f a)
  change (H *ᵥ ssVal _ (gam ((2*j) • ω δ g) ℚ (e k))) (Prod.map f f a) *
      algebraMap ℚ ℚ ((flagY _)⁻¹ (e k) (e b)) =
    (writtenInclusionFlagValues e f a.1 k * writtenInclusionFlagValues e f a.2 k) *
      (flagY _)⁻¹ (e k) (e b)
  change (H *ᵥ ssVal _ (gam ((2*j) • ω δ g) ℚ (e k))) (Prod.map f f a) = _ at atFlag
  rw [atFlag]
  simp [tensorOfTwo_apply, writtenInclusionFlagValues]


set_option maxHeartbeats 1300000 in
theorem writtenTableauInclusion_poly {Γ : Ctx} {δ g j : Γ.ι → ℕ}
    (hδ : PolyU Γ δ) (hg : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*j i)) :
    Poly Γ fun i => writtenTableauInclusion
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i)))) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let upper := Flags.power hδ hg hm.toPoly roomBound fun _ => le_rfl
  let lower := Flags.power hδ hg hj.toPoly roomBound fun _ => by omega
  let r i := Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))
  let u i := Enumeration.card (SST (j i • ω (δ i) (g i)))
  let er := PolyEnum.fin upper.enum.enumCard
  let eu := PolyEnum.fin lower.enum.enumCard
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f i := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
  have he := periodEnumerationIndex_poly upper.enum
  have hf := periodEnumerationIndex_poly lower.enum
  have inv := Poly.submatrix (e := fun i => ⇑(e i)) (e' := fun i => ⇑(e i))
    er er upper.flagged.inv.poly he he
  have points : Poly Γ fun i => writtenInclusionFlagValues (e i) (f i) :=
    Poly.submatrix (e := fun i => ⇑(f i)) (e' := fun i => ⇑(e i))
      eu er (upper.flagged.points lower).poly hf he
  have values : Poly Γ fun i =>
      Matrix.of (fun (a : Fin (u i) × Fin (u i)) k =>
        writtenInclusionFlagValues (e i) (f i) a.1 k *
        writtenInclusionFlagValues (e i) (f i) a.2 k) := by
    apply Poly.lam (eu.prod eu)
    apply Poly.lam er.weaken
    let Δ := (Γ.all fun i => Fin (u i) × Fin (u i)).all fun q => Fin (r q.1)
    have a : Poly Δ fun q => q.1.2.1.1 := Poly.var.weaken.fst
    have b : Poly Δ fun q => q.1.2.1.2 := Poly.var.weaken.snd
    have k : Poly Δ fun q => q.2.1 := Poly.var
    exact ((points.weaken.weaken.app a).app k).rat_mul ((points.weaken.weaken.app b).app k)
  exact (Poly.matrix_mul (Poly.const (1 : ℚ)) er values inv).congr fun i =>
    (writtenTableauInclusion_eq_flags (e i) (f i)).symm

end PrimeFiltration.OneField
