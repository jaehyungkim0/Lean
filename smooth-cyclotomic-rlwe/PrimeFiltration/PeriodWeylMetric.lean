import PrimeFiltration.PeriodFlagBlocksCost

namespace PrimeFiltration.OneField
open QL QL.Shape QL.Weyl Matrix Module NumberField

/-- Compute the metric in any enumerated semistandard tableau basis from
the original written Gram matrix in the input pseudo-basis. -/
noncomputable def writtenWeylMetric {n d r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (G : Matrix (Fin d) (Fin d) (Fin n → ℚ)) (ν : Shape d) (e : Fin r ≃ SST ν) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  let γ a := Weyl.gam ν ℚ (e a)
  let inverse := ((Weyl.flagY ν)⁻¹).submatrix e e
  periodRationalPullback
    (fun a b => periodBirdDetCoeff T (flagBlockMatrix (fun _ => -1) ν
      (periodRationalPullback G (γ a) (γ b)))) inverse inverse

set_option maxHeartbeats 1300000 in
/-- Cost uniform in rank and shape, given the enumeration room for the
original rational flag geometry. -/
theorem writtenWeylMetric_poly {Γ : Ctx} {n d : Γ.ι → ℕ} {ν : ∀ i, Shape (d i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {G : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (frame : Flags Γ ν) (hT : Poly Γ T) (hG : Poly Γ G) :
    Poly Γ fun i => writtenWeylMetric (T i) (G i) (ν i) (Enumeration.equiv (SST (ν i))) := by
  let shape := frame.flagged
  let r i := Enumeration.card (SST (ν i))
  let er := PolyEnum.fin frame.enum.enumCard
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hd
  let label (i : Γ.ι) := ⇑(Enumeration.equiv (SST (ν i)))
  have index := periodEnumerationIndex_poly frame.enum
  have inv := Poly.submatrix (e := label) (e' := label) er er shape.inv.poly index index
  let gamma i (q : Fin (r i)) := Weyl.gam (ν i) ℚ (label i q)
  have hγ : Poly Γ gamma := by
    apply Poly.lam er
    exact shape.γ.weaken.app index
  have cols : PolyU Γ fun i => (ν i).cols := PolyU.of_bd frame.shape.shape_cols frame.bd_cols
  unfold writtenWeylMetric
  dsimp only
  apply periodRationalPullback_poly en er er _ inv inv
  apply Poly.lam er
  apply Poly.lam er.weaken
  let Δ := (Γ.all fun i => Fin (r i)).all fun v => Fin (r v.1)
  have a : Poly Δ fun v => v.1.2.1 := Poly.var.weaken
  have b : Poly Δ fun v => v.2.1 := Poly.var
  have G' := periodRationalPullback_poly en.weaken.weaken ed.weaken.weaken ed.weaken.weaken
    hG.weaken.weaken (hγ.weaken.weaken.app a) (hγ.weaken.weaken.app b)
  have block := flagBlockMatrix_poly en.weaken.weaken hd.weaken.weaken frame.shape.weaken.weaken cols.weaken.weaken G'
  exact periodBirdDetCoeff_poly hn.weaken.weaken (hd.un_mul cols).weaken.weaken hT.weaken.weaken block

variable {p n d r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1200000 in
/-- The written output is the intrinsic Weyl metric, for all shapes. -/
theorem writtenWeylMetric_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (G : Matrix (Fin d) (Fin d) (Fin n → ℚ))
    (ν : Shape d) (e : Fin r ≃ SST ν) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    (writtenWeylMetric T G ν e).map θ.equivFun.symm =
      (ssForm ν (G.map θ.equivFun.symm)).submatrix e e := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let γ (a : Fin r) := Weyl.gam ν ℚ (e a)
  let I := ((Weyl.flagY ν)⁻¹).submatrix e e
  let H := G.map θ.equivFun.symm
  let M := ssForm ν H
  let B : Matrix (Fin r) (Fin r) (Fin n → ℚ) := fun a b =>
    periodBirdDetCoeff T (flagBlockMatrix (fun _ => -1) ν (periodRationalPullback G (γ a) (γ b)))
  let D : Matrix (SST ν) (SST ν) F := of fun a b =>
    ssVal ν (Weyl.gam ν F a) ⬝ᵥ M *ᵥ ssVal ν (Weyl.gam ν F b)
  change (periodRationalPullback B I I).map θ.equivFun.symm = M.submatrix e e
  have value : B.map θ.equivFun.symm = D.submatrix e e := by
    apply Matrix.ext
    intro a b
    change θ.equivFun.symm (periodBirdDetCoeff T
      (flagBlockMatrix (fun _ => -1) ν (periodRationalPullback G (γ a) (γ b)))) = D (e a) (e b)
    rw [decode_periodBirdDetCoeff hz pres size, flagBlockMatrix_decode hz pres, flagBlockMatrix_det,
      periodRationalPullback_eq]
    have gmap (u : Fin r) : (γ u).map (Rat.cast : ℚ → F) = Weyl.gam ν F (e u) := by
      rw [← gam_map ν (Rat.castHom F)]
      rfl
    rw [gmap a, gmap b]
    symm
    simp only [D, Matrix.of_apply, M, ssForm, ← mulVec_mulVec, dotProduct_mulVec _ (yM _ _)ᵀ,
      vecMul_transpose, yM_mulVec_ssVal]
    rw [form_eq_prod]
    exact Finset.prod_congr rfl fun c _ => factor_eq_det (ν.len_le c) H _ _
  rw [periodRationalPullback_eq, value]
  have inv : I.map (Rat.cast : ℚ → F) = (Weyl.flagInv ν F).submatrix e e := rfl
  rw [inv]
  have eM : M = (Weyl.flagInv ν F)ᵀ * D * (Weyl.flagInv ν F) := eq_conj_flagInv M
  rw [eM]
  simp only [Matrix.submatrix_mul_equiv, Matrix.transpose_submatrix]

end PrimeFiltration.OneField
