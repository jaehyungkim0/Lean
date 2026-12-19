import PrimeFiltration.PeriodIdealNorm
import PrimeFiltration.PeriodImprovementCutTransport
import QL.P01.Data.Input.Degree

namespace PrimeFiltration.OneField

open QL Matrix NumberField Module

/-- Exact rational comparison for the degree of a written field line.
`X` contains the period-coordinate coefficient group for the vector `y`. -/
noncomputable def writtenImprovementLineDegree {n r : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (G : WrittenCovariance (n := n) (r := r))
    (X : Submodule ℤ (Fin n → ℚ)) (y : Fin r → Fin n → ℚ) (x : ℚ) : Prop :=
  (Matrix.of (rankBasis n X)).det^2 *
    (periodRegular T (periodDotProduct T y (fun i => periodDotProduct T (G i) y))).det * x^n ≤ 1

theorem writtenImprovementLineDegree_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {G : ∀ i, WrittenCovariance (n := n i) (r := r i)}
    {X : ∀ i, Submodule ℤ (Fin (n i) → ℚ)} {y : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    {x : Γ.ι → ℚ} (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hG : Poly Γ G)
    (hX : Poly Γ X) (hy : Poly Γ y) (hx : Poly Γ x) :
    Poly Γ fun i => writtenImprovementLineDegree (T i) (G i) (X i) (y i) (x i) := by
  let er := PolyEnum.fin hr
  have mulVec : Poly Γ fun i a => periodDotProduct (T i) (G i a) (y i) :=
    Poly.lam er (periodDotProduct_poly hn.weaken hr.weaken hT.weaken (hG.weaken.app Poly.var) hy.weaken)
  have value := periodDotProduct_poly hn hr hT hy mulVec
  have norm := Poly.det (Poly.const (1 : ℚ)) (periodRegular_poly hT value)
  have basis := Poly.det (Poly.const (1 : ℚ)) (hX.rankBasis (PolyEnum.fin hn)).matrix_of
  exact ((((basis.rat_pow (Poly.un_const 2)).rat_mul norm).rat_mul (hx.rat_pow hn)).rat_le (Poly.const 1))

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]
    {I : Type} [Fintype I]

set_option maxHeartbeats 1200000 in
theorem writtenImprovementLineDegree_iff (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (e : Fin r ≃ I) (G : WrittenCovariance (n := n) (r := r))
    (X : Submodule ℤ (Fin n → ℚ)) (fg : X.FG)
    (y : Fin r → Fin n → ℚ) (ynz : periodReadTableau θ e y ≠ 0)
    (J : FractionalIdealOf E) (Jnz : J ≠ 0)
    (Jwrite : X.map (θ.equivFun.symm.restrictScalars ℤ).toLinearMap = NumberFields.grp J)
    (H : Metric E I) (hOver : H.Over (decodeTableauForm θ e G)) {x : ℚ} (hx : 0 < x) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    writtenImprovementLineDegree T G X y x ↔ Real.log x ≤ 2*H.degree (idealLine J (periodReadTableau θ e y)) := by
  classical
  intro T
  let C := Matrix.of (rankBasis n X)
  let u := periodReadTableau θ e y
  let B := decodeTableauForm θ e G
  let v := periodDotProduct T y (fun i => periodDotProduct T (G i) y)
  let d := H.degree (idealLine J u)
  let m := (periodRegular T v).det
  have Cnorm : |C.det| = FractionalIdeal.absNorm J := periodGroupDet_absNorm hz pres X fg Jnz Jwrite
  have bEq : G.map θ.equivFun.symm = B.submatrix e e := by
    ext i j
    simp only [B, decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, e.symm_apply_apply]
  have yEq : (fun i => θ.equivFun.symm (y i)) = u ∘ e := by
    funext i
    change θ.equivFun.symm (y i) = θ.equivFun.symm (y (e.symm (e i)))
    rw [e.symm_apply_apply]
  have mulVec : (fun i => θ.equivFun.symm (periodDotProduct T (G i) y)) =
      (B *ᵥ u) ∘ e := by
    funext i
    have h := decode_periodDotProduct hz pres size (G i) y
    change θ.equivFun.symm (periodDotProduct T (G i) y) =
      (fun a => (G.map θ.equivFun.symm) i a) ⬝ᵥ (fun a => θ.equivFun.symm (y a)) at h
    rw [bEq, yEq] at h
    change _ = ((fun a => B (e i) a) ∘ e) ⬝ᵥ (u ∘ e) at h
    rwa [periodDot_reindex] at h
  have scalar : θ.equivFun.symm v = u ⬝ᵥ B *ᵥ u := by
    have eq := decode_periodDotProduct hz pres size y (fun i => periodDotProduct T (G i) y)
    change θ.equivFun.symm v = _ at eq
    rwa [yEq, mulVec, periodDot_reindex] at eq
  have mEq : m = Algebra.norm ℚ (u ⬝ᵥ B *ᵥ u) := by
    change (periodRegular T v).det = _
    rw [periodRegular_eq hz pres size, ← Algebra.norm_eq_matrix_det θ, scalar]
  have detCalc : (gramOn B.bilin (fun _ : Unit => u)).det = u ⬝ᵥ B *ᵥ u := by
    rw [det_unique]
    rfl
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have expEq : Real.exp (-(2*(n : ℝ)*d)) = ((C.det^2*m : ℚ) : ℝ) := by
    have h := hOver.exp_deg_eq (isPseudoBasis_idealLine Jnz ynz)
    change Real.exp (-(2*(finrank ℚ E : ℝ)*d)) = _ at h
    rw [normDet, show (∏ _ : Unit, J) = J by simp, detCalc, ← mEq, ← Cnorm, sq_abs] at h
    simpa only [dim] using h
  change C.det^2*m*x^n ≤ 1 ↔ Real.log x ≤ 2*d
  rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, Rat.cast_pow, Rat.cast_one, ← expEq]
  have castX : (x : ℝ)^n = Real.exp ((n : ℝ)*Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log (Rat.cast_pos.2 hx)]
  rw [castX, ← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
  have npos : (0 : ℝ) < n := by rw [← dim]; exact Nat.cast_pos.2 finrank_pos
  calc
    _ ↔ (n : ℝ)*(Real.log x-2*d) ≤ 0 := by ring_nf
    _ ↔ _ := ⟨fun h => sub_nonpos.1 (nonpos_of_mul_nonpos_right h npos),
      fun h => mul_nonpos_of_nonneg_of_nonpos npos.le (sub_nonpos.2 h)⟩

end PrimeFiltration.OneField
