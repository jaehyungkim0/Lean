import PrimeFiltration.PeriodRationalPullback
import PrimeFiltration.PeriodWriteLinePower
import QL.P01.Data.Flag

namespace PrimeFiltration.OneField
open QL QL.Shape QL.Weyl Matrix Module NumberField
open RankOne

/-- The Gram values on the rational flag vectors are powers of leading
minors. The final change of basis uses only a rational matrix. -/
noncomputable def periodRectangularMetric {n δ g r : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (G : Matrix (Fin δ) (Fin δ) (Fin n → ℚ))
    (γ : Fin r → Matrix (Fin δ) (Fin g) ℚ) (inverse : Matrix (Fin r) (Fin r) ℚ)
    (m : ℕ) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  periodRationalPullback
    (fun a b => periodPowCoeff T (periodDetCoeff T g (periodRationalPullback G (γ a) (γ b))) m)
    inverse inverse

theorem periodRectangularMetric_poly {Γ : Ctx} {n δ r m : Γ.ι → ℕ} {g : ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {G : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (Fin (n i) → ℚ)}
    {γ : ∀ i, Fin (r i) → Matrix (Fin (δ i)) (Fin g) ℚ}
    {inverse : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hd : PolyEnum Γ fun i => Fin (δ i))
    (hr : PolyEnum Γ fun i => Fin (r i)) (hm : PolyU Γ m) (hT : Poly Γ T)
    (hG : Poly Γ G) (hγ : Poly Γ γ) (hInv : Poly Γ inverse) :
    Poly Γ fun i => periodRectangularMetric (T i) (G i) (γ i) (inverse i) (m i) := by
  apply periodRationalPullback_poly hn hr hr _ hInv hInv
  apply Poly.lam hr
  apply Poly.lam hr.weaken
  let Δ := (Γ.all fun i => Fin (r i)).all fun u => Fin (r u.1)
  have a : Poly Δ fun u => u.1.2.1 := Poly.var.weaken
  have b : Poly Δ fun u => u.2.1 := Poly.var
  have pulled := periodRationalPullback_poly hn.weaken.weaken hd.weaken.weaken (PolyEnum.const (ι := Fin g))
    hG.weaken.weaken (hγ.weaken.weaken.app a) (hγ.weaken.weaken.app b)
  have det := periodDetCoeff_poly hn.weaken.weaken hT.weaken.weaken pulled
  exact periodPowCoeff_poly hn.weaken.weaken hm.weaken.weaken hT.weaken.weaken det

variable {p n δ g m r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

private theorem rectangularFlagGram (hg : g ∈ Set.Ioo 0 δ) (H : Matrix (Fin δ) (Fin δ) F)
    (Q Q' : SST (m • ω δ g)) :
    let ν := m • ω δ g
    ssVal ν (Weyl.gam ν F Q) ⬝ᵥ ssForm ν H *ᵥ ssVal ν (Weyl.gam ν F Q') =
      ((((Weyl.gam ν F Q)ᵀ * H * Weyl.gam ν F Q').submatrix
        (Fin.castLE hg.2.le) (Fin.castLE hg.2.le)).det)^m := by
  dsimp only
  simp only [ssForm, ← mulVec_mulVec, dotProduct_mulVec _ (yM _ _)ᵀ, vecMul_transpose]
  simp only [yM_mulVec_ssVal]
  rw [form_eq_prod]
  let D := (Weyl.gam (m • ω δ g) F Q)ᵀ * H * Weyl.gam (m • ω δ g) F Q'
  have same (c : ℕ) (hc : c ≤ δ) (eq : c = g) :
      (D.submatrix (Fin.castLE hc) (Fin.castLE hc)).det =
      (D.submatrix (Fin.castLE hg.2.le) (Fin.castLE hg.2.le)).det := by
    subst c
    rfl
  refine (Finset.prod_congr (g := fun _ => (D.submatrix (Fin.castLE hg.2.le) (Fin.castLE hg.2.le)).det)
    rfl (fun i _ => ?_)).trans ?_
  · rw [factor_eq_det]
    exact same _ _ (Shape.len_smul_ω hg.2.le i)
  · simp [Shape.cols_ω hg.1 hg.2.le, D]

/-- The reconstructed form is the intrinsic Weyl metric after reindexing
the semistandard tableaux. -/
theorem periodRectangularMetric_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (hg : g ∈ Set.Ioo 0 δ) (G : Matrix (Fin δ) (Fin δ) (Fin n → ℚ))
    (e : Fin r ≃ SST (m • ω δ g)) :
    let ν := m • ω δ g
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let γ (a : Fin r) := (Weyl.gam ν ℚ (e a)).submatrix id (Fin.castLE hg.2.le)
    let inv := ((Weyl.flagY ν)⁻¹).submatrix e e
    (periodRectangularMetric T G γ inv m).map θ.equivFun.symm =
      (ssForm ν (G.map θ.equivFun.symm)).submatrix e e := by
  let ν := m • ω δ g
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let γ (a : Fin r) := (Weyl.gam ν ℚ (e a)).submatrix id (Fin.castLE hg.2.le)
  let I := ((Weyl.flagY ν)⁻¹).submatrix e e
  let H := G.map θ.equivFun.symm
  let M := ssForm ν H
  let B : Matrix (Fin r) (Fin r) (Fin n → ℚ) := fun a b =>
    periodPowCoeff T (periodDetCoeff T g (periodRationalPullback G (γ a) (γ b))) m
  let D : Matrix (SST ν) (SST ν) F := of fun a b =>
    ssVal ν (Weyl.gam ν F a) ⬝ᵥ M *ᵥ ssVal ν (Weyl.gam ν F b)
  change (periodRationalPullback B I I).map θ.equivFun.symm = M.submatrix e e
  have value : B.map θ.equivFun.symm = D.submatrix e e := by
    apply Matrix.ext
    intro a b
    change θ.equivFun.symm (periodPowCoeff T
      (periodDetCoeff T g (periodRationalPullback G (γ a) (γ b))) m) = _
    rw [decode_periodPowCoeff hz pres size, decode_periodDetCoeff hz pres size, periodRationalPullback_eq]
    change _ = D (e a) (e b)
    rw [show D (e a) (e b) = _
      from rectangularFlagGram (m := m) hg H (e a) (e b)]
    have gmap (t : Fin r) : (γ t).map (Rat.cast : ℚ → F) =
        (Weyl.gam ν F (e t)).submatrix id (Fin.castLE hg.2.le) := by
      rw [← gam_map ν (Rat.castHom F)]
      rfl
    rw [gmap a, gmap b]
    congr 2
  rw [periodRationalPullback_eq, value]
  have inv : I.map (Rat.cast : ℚ → F) = (Weyl.flagInv ν F).submatrix e e := rfl
  rw [inv]
  have eM : M = (Weyl.flagInv ν F)ᵀ * D * (Weyl.flagInv ν F) := eq_conj_flagInv M
  rw [eM]
  simp only [Matrix.submatrix_mul_equiv, Matrix.transpose_submatrix]

end PrimeFiltration.OneField
