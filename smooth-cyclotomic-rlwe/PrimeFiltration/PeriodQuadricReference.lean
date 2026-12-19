import PrimeFiltration.PeriodQuadricInclusion
import PrimeFiltration.PeriodWeylMetric

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField

/-- The base point for flag-functional rounding, in written coordinates. -/
def writtenTableauPsiZero {n r u : ℕ} (I : Matrix (Fin u × Fin u) (Fin r) ℚ)
    (H : Matrix (Fin u) (Fin u) (Fin n → ℚ)) : Fin r → Fin n → ℚ :=
  fun a => ∑ ij : Fin u × Fin u, I ij a • H ij.1 ij.2

theorem writtenTableauPsiZero_poly {Γ : Ctx} {n r u : Γ.ι → ℕ}
    {I : ∀ i, Matrix (Fin (u i) × Fin (u i)) (Fin (r i)) ℚ}
    {H : ∀ i, Matrix (Fin (u i)) (Fin (u i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hu : PolyU Γ u) (hI : Poly Γ I) (hH : Poly Γ H) :
    Poly Γ fun i => writtenTableauPsiZero (I i) (H i) := by
  let eu := PolyEnum.fin hu
  apply Poly.lam (PolyEnum.fin hr)
  apply Poly.lam (PolyEnum.fin hn).weaken
  simp only [writtenTableauPsiZero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ (eu.prod eu).weaken.weaken)
  let Δ := (Γ.all fun i => Fin (r i)).all fun q => Fin (n q.1)
  let Ω := Δ.ext (fun q => Fin (u q.1.1) × Fin (u q.1.1)) fun _ a => a ∈ Finset.univ
  have pair : Poly Ω fun q => q.2.1 := Poly.var
  have a : Poly Ω fun q => q.1.1.2.1 := Poly.var.weaken.weaken
  have t : Poly Ω fun q => q.1.2.1 := Poly.var.weaken
  exact ((hI.weaken.weaken.weaken.app pair).app a).rat_mul
    (((hH.weaken.weaken.weaken.app pair.fst).app pair.snd).app t)

theorem writtenTableauPsiZero_eq {E : Type} [Field E] [NumberField E] [Part3.Apps] [Pow2Rule]
    {n δ g j r u : ℕ} (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ)
    (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g))
    (H : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (metric : H.map θ.equivFun.symm = (calculus U hg j).L'.T.submatrix f f) (a : Fin r) :
    θ.equivFun.symm (writtenTableauPsiZero (writtenTableauInclusion e f) H a) =
      (calculus U hg j).psi₀ (e a) := by
  let C := calculus U hg j
  let pair := f.prodCongr f
  change θ.equivFun.symm (∑ ij : Fin u × Fin u, writtenTableauInclusion e f ij a • H ij.1 ij.2) =
    ∑ ij : SST (j • ω δ g) × SST (j • ω δ g), C.incl ij (e a) * C.L'.T ij.1 ij.2
  rw [map_sum, ← pair.sum_comp]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [map_smul, Rat.smul_def]
  have h := congrFun₂ metric ij.1 ij.2
  change θ.equivFun.symm (H ij.1 ij.2) = C.L'.T (pair ij).1 (pair ij).2 at h
  rw [h]
  congr 1
  change ((Int.cast ((incl δ g j) (pair ij) (e a)) : ℚ) : E) =
    (Int.cast ((incl δ g j) (pair ij) (e a)) : E)
  simp

end PrimeFiltration.OneField
