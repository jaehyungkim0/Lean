import PrimeFiltration.PeriodDeterminantSeed
import PrimeFiltration.PeriodSketchAcceptance
import QL.Lattice.Hermitian.Module.Image

namespace PrimeFiltration.RankOne
open QL QL.P01 OneField Module NumberField Matrix
open scoped MatrixOrder

/-- The exact acceptance predicate for an approximate square-root step on
a line. Its center is four times the requested error in the base metric. -/
def periodRootAccept {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (h x : Fin n → ℚ) (ρ : ℚ) : Prop :=
  periodAbsLe T (fun _ _ => x - (4*ρ : ℚ) • h) (fun _ _ => ρ • h : Matrix (Fin 1) (Fin 1) (Fin n → ℚ))

theorem periodRootAccept_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {h x : ∀ i, Fin (n i) → ℚ} {ρ : Γ.ι → ℚ}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hT : Poly Γ T) (hh : Poly Γ h) (hx : Poly Γ x)
    (hρ : Poly Γ ρ) :
    Poly Γ fun i => periodRootAccept (T i) (h i) (x i) (ρ i) := by
  have diff : Poly Γ fun i => x i - (4*ρ i : ℚ) • h i := by
    apply Poly.lam hn
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    poly
  have cap : Poly Γ fun i => (ρ i : ℚ) • h i := by
    apply Poly.lam hn
    simp only [Pi.smul_apply, smul_eq_mul]
    poly
  exact periodAbsLe_poly hT
    (Poly.lam PolyEnum.const (Poly.lam PolyEnum.const diff.weaken.weaken))
    (Poly.lam PolyEnum.const (Poly.lam PolyEnum.const cap.weaken.weaken))

private theorem scalar_form_le (x y : ℝ) :
    formMatrix x ≤ formMatrix y ↔ x ≤ y := by
  rw [Matrix.le_iff]
  have diag : formMatrix y - formMatrix x =
      Matrix.diagonal (fun _ => y-x) := by
    ext i j
    have eq : i = j := Subsingleton.elim _ _
    subst j
    simp [formMatrix]
  rw [diag, Matrix.posSemidef_diagonal_iff]
  exact ⟨fun h => sub_nonneg.1 (h 0), fun h _ => sub_nonneg.2 h⟩

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodRootAccept_iff (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (h x : Fin n → ℚ) (ρ : ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    periodRootAccept T h x ρ ↔ ∀ v : Place F,
      |v (θ.equivFun.symm x) - 4*(ρ : ℝ)*v (θ.equivFun.symm h)| ≤ (ρ : ℝ)*v (θ.equivFun.symm h) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let B : Matrix (Fin 1) (Fin 1) (Fin n → ℚ) := fun _ _ => x - (4*ρ : ℚ) • h
  let C : Matrix (Fin 1) (Fin 1) (Fin n → ℚ) := fun _ _ => ρ • h
  change periodAbsLe T B C ↔ _
  have test : periodAbsLe T B C ↔ AbsLe (B.map θ.equivFun.symm) (C.map θ.equivFun.symm) :=
    periodAbsLe_iff hz pres size realField B C
  rw [test]
  let H := θ.equivFun.symm h
  let X := θ.equivFun.symm x
  have left (v : Place F) : v (θ.equivFun.symm (x - (4*ρ : ℚ) • h)) = v X - 4*(ρ : ℝ)*v H := by
    simp only [map_sub, map_smul, Rat.smul_def, map_mul, map_ratCast, Rat.cast_mul, Rat.cast_ofNat, map_ofNat]
    rfl
  have right (v : Place F) : v (θ.equivFun.symm (ρ • h)) = (ρ : ℝ)*v H := by
    simp only [map_smul, Rat.smul_def, map_mul, map_ratCast]
    rfl
  unfold AbsLe TotLe
  rw [← forall_and]
  apply forall_congr'
  intro v
  have first : (B.map θ.equivFun.symm).map v = formMatrix (v X - 4*(ρ : ℝ)*v H) :=
    Matrix.ext fun _ _ => left v
  have second : (-(B.map θ.equivFun.symm)).map v = formMatrix (-(v X - 4*(ρ : ℝ)*v H)) := by
    apply Matrix.ext
    intro i j
    change v (-θ.equivFun.symm (x - (4*ρ : ℚ) • h)) = _
    rw [map_neg, left]
    rfl
  have neutral : (C.map θ.equivFun.symm).map v = formMatrix ((ρ : ℝ)*v H) :=
    Matrix.ext fun _ _ => right v
  rw [first, second, neutral, scalar_form_le, scalar_form_le, abs_le]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨neg_le.mp h₂, h₁⟩, fun ⟨h₁,h₂⟩ => ⟨h₂, neg_le.mpr h₁⟩⟩

/-- An accepted sample in the dual of the squared line gives an integral
form on the original line. Its scale is at most twenty times the trial
tolerance, with the positive lower bound from Corollary 19.6. -/
theorem periodRootForm_spec (I : FractionalIdealOf F) (H : F) (pos : ∀ v : Place F, 0 < v H)
    (k : ℕ) (X : F) (ρ : ℚ) (hρ : 0 < ρ)
    (membership : (fun _ : Fin 1 => X) ∈ dualModule (powerLine I H pos (2*k)).carrierModule)
    (accept : ∀ v : Place F, |v X - 4*(ρ : ℝ)*(v H)^k| ≤ (ρ : ℝ)*(v H)^k) :
    let F' := formMatrix ((4 : F)*X)
    (powerLine I H pos k).IsIntegralForm F' ∧
    TotLe (((12*ρ : ℚ) : F) • formMatrix (H^k)) F' ∧
    TotLe F' (((20*ρ : ℚ) : F) • formMatrix (H^k)) := by
  have sr : (0 : ℝ) < ρ := Rat.cast_pos.2 hρ
  have lower (v : Place F) : 12*(ρ : ℝ)*(v H)^k ≤ 4*v X := by
    linarith [(abs_le.1 (accept v)).1]
  have upper (v : Place F) : 4*v X ≤ 20*(ρ : ℝ)*(v H)^k := by
    linarith [(abs_le.1 (accept v)).2]
  have strict (v : Place F) : 0 < 4*v X :=
    (by positivity [pos v] : 0 < 12*(ρ : ℝ)*(v H)^k).trans_le (lower v)
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy
    have Hx : ∀ i, x i ∈ I^k := mem_directSumOfIdeals.1 hx
    have Hy : ∀ i, y i ∈ I^k := mem_directSumOfIdeals.1 hy
    have prod : (fun _ : Fin 1 => x 0 * y 0) ∈ (powerLine I H pos (2*k)).carrierModule := by
      apply mem_directSumOfIdeals.2
      intro i
      rw [two_mul, pow_add]
      exact FractionalIdeal.mul_mem_mul (Hx 0) (Hy 0)
    have integer := mem_dualModule.1 membership _ prod
    simp only [dotProduct, Fin.sum_univ_one] at integer
    have four : IsIntegral ℤ (4 : F) := isIntegral_natCast 4
    have result := four.mul integer
    simp only [formMatrix, dotProduct, mulVec, Fin.sum_univ_one]
    convert result using 1
    all_goals first | exact Subsingleton.elim _ _ | ring
  · intro v t _ tz
    have ne : t 0 ≠ 0 := fun eq => tz (funext fun i => Subsingleton.elim i 0 ▸ eq)
    simp only [formMatrix, dotProduct, mulVec, Matrix.map_apply, map_mul, map_ofNat, Fin.sum_univ_one]
    nlinarith [mul_pos (sq_pos_of_ne_zero ne) (strict v)]
  · intro v
    rw [Matrix.map_smul_ringHom, map_ratCast]
    change formMatrix (((12*ρ : ℚ) : ℝ) * v (H^k)) ≤ formMatrix (v (4*X))
    rw [scalar_form_le, map_pow, map_mul, map_ofNat, Rat.cast_mul, Rat.cast_ofNat]
    linarith [lower v]
  · intro v
    rw [Matrix.map_smul_ringHom, map_ratCast]
    change formMatrix (v (4*X)) ≤ formMatrix (((20*ρ : ℚ) : ℝ) * v (H^k))
    rw [scalar_form_le, map_pow, map_mul, map_ofNat, Rat.cast_mul, Rat.cast_ofNat]
    linarith [upper v]

end PrimeFiltration.RankOne
