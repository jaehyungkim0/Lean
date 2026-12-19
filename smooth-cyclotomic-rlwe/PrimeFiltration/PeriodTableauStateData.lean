import PrimeFiltration.ProjectionRecurrenceCost
import PrimeFiltration.PeriodCalculusMapsCost

namespace PrimeFiltration.OneField
open QL QL.Shape QL.Square Matrix

/-- The input-order projection with rational coefficients and column action. -/
noncomputable def rationalTableauProject {δ g j r : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) :
    Matrix (Fin r × Fin r) (Fin r × Fin r) ℚ :=
  ((projLowMat hg (2*j)).submatrix (Prod.map e e) (Prod.map e e))ᵀ

set_option maxHeartbeats 900000 in
theorem rationalTableauProject_poly {Γ : Ctx} {δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2 * (2*j i))) :
    Poly Γ fun i => rationalTableauProject (hg i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) := by
  have hp := periodCalculusProject_poly hg (PolyEnum.const (ι := Fin 1)) hδ hg' hj roomBound
  let m i := 2*j i
  have hm : PolyU Γ m := (Poly.un_const 2).un_mul hj
  let frame := (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base.enum
  let r := PolyEnum.fin frame.enumCard
  apply Poly.lam (r.prod r)
  apply Poly.lam (r.prod r).weaken
  let J (i : Γ.ι) := Fin (Enumeration.card (SST (m i • ω (δ i) (g i))))
  let Ω := (Γ.all fun i => J i × J i).all fun u => J u.1 × J u.1
  have a : Poly Ω fun u => u.1.2.1 := Poly.var.weaken
  have b : Poly Ω fun u => u.2.1 := Poly.var
  have entry := ((hp.weaken.weaken.app a).app b).app (Poly.const (0 : Fin 1))
  exact entry.rat_neg.congr fun _ => neg_neg _

/-- Read one period-coordinate column of a written form as a vector. -/
def tableauCoefficientColumn {n r : ℕ} (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (a : Fin n) (q : Fin (r*r)) : ℚ :=
  B (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2 a

/-- Rebuild the residual and weighted covariance separately in each period
coordinate, using the rational projection and the full covariance history. -/
def recomputeTableauState {n r : ℕ}
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) ℚ)
    (K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (history : List (Matrix (Fin r) (Fin r) (Fin n → ℚ))) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) × Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  let flat := P.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  let result a := recomputeProjectionState flat (tableauCoefficientColumn K a)
    (history.map fun B => tableauCoefficientColumn B a)
  (fun i j a => (result a).1 (finProdFinEquiv (i,j)),
    fun i j a => (result a).2 (finProdFinEquiv (i,j)))

theorem tableauCoefficientColumn_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)} {a : ∀ i, Fin (n i)}
    (hr : PolyU Γ r) (hB : Poly Γ B) (ha : Poly Γ a) :
    Poly Γ fun i => tableauCoefficientColumn (B i) (a i) := by
  apply Poly.lam (PolyEnum.fin (hr.un_mul hr))
  let Δ := Γ.all fun i => Fin (r i*r i)
  have pair : Poly Δ fun p => finProdFinEquiv.symm p.2.1 :=
    hr.toPoly.weaken.fin_prodEquiv_symm Poly.var
  exact ((hB.weaken.app pair.fst).app pair.snd).app ha.weaken

set_option maxHeartbeats 900000 in
theorem recomputeTableauState_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {P : ∀ i, Matrix (Fin (r i) × Fin (r i)) (Fin (r i) × Fin (r i)) ℚ}
    {K : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {history : ∀ i, List (Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ))}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyU Γ r)
    (hP : Poly Γ P) (hK : Poly Γ K) (hHistory : Poly Γ history) :
    Poly Γ fun i => recomputeTableauState (P i) (K i) (history i) := by
  let Δ := Γ.all fun i => Fin (n i)
  let flatEnum := PolyEnum.fin (hr.un_mul hr)
  have pair : Poly (Γ.all fun i => Fin (r i*r i)) fun p => finProdFinEquiv.symm p.2.1 :=
    hr.toPoly.weaken.fin_prodEquiv_symm Poly.var
  have flat := Poly.submatrix (e := fun _ => ⇑finProdFinEquiv.symm)
    (e' := fun _ => ⇑finProdFinEquiv.symm) flatEnum flatEnum hP pair pair
  have K' := tableauCoefficientColumn_poly (Γ := Δ) hr.weaken hK.weaken Poly.var
  have hist : Poly Δ fun p => (history p.1).map fun B => tableauCoefficientColumn B p.2.1 := by
    apply Poly.list_map hHistory.weaken
    exact tableauCoefficientColumn_poly hr.weaken.weaken Poly.var Poly.var.weaken
  have state :=  recomputeProjectionState_poly flatEnum.weaken flat.weaken K' hist
  have stateAt := Poly.lam (f := fun i a =>
    recomputeProjectionState ((P i).submatrix finProdFinEquiv.symm finProdFinEquiv.symm)
      (tableauCoefficientColumn (K i) a) ((history i).map fun B => tableauCoefficientColumn B a)) hn state
  let er := PolyEnum.fin hr
  let Ω := ((Γ.all fun i => Fin (r i)).all fun u => Fin (r u.1)).all fun u => Fin (n u.1.1)
  have i : Poly Ω fun q => q.1.1.2.1 := Poly.var.weaken.weaken
  have j : Poly Ω fun q => q.1.2.1 := Poly.var.weaken
  have a : Poly Ω fun q => q.2.1 := Poly.var
  have addr := hr.toPoly.weaken.weaken.weaken.fin_prodEquiv (i.mk j)
  have out := stateAt.weaken.weaken.weaken.app a
  exact (Poly.lam er (Poly.lam er.weaken (Poly.lam hn.weaken.weaken (out.fst.app addr)))).mk
    (Poly.lam er (Poly.lam er.weaken (Poly.lam hn.weaken.weaken (out.snd.app addr))))

end PrimeFiltration.OneField
