import PrimeFiltration.PeriodImprovementAxis
import PrimeFiltration.PeriodMatrixArithmetic

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix Module NumberField

def periodDotProduct {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x y : Fin r → Fin n → ℚ) : Fin n → ℚ :=
  ∑ a : Fin r, periodProduct T (x a) (y a)

theorem periodDotProduct_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x y : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hx : Poly Γ x) (hy : Poly Γ y) :
    Poly Γ fun i => periodDotProduct (T i) (x i) (y i) := by
  apply Poly.lam (PolyEnum.fin hn)
  simp only [periodDotProduct, Finset.sum_apply]
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ (PolyEnum.fin hr).weaken)
  let Δ := Γ.all fun i => Fin (n i)
  let Ω := Δ.ext (fun i => Fin (r i.1)) fun _ a => a ∈ Finset.univ
  have a : Poly Ω fun q => q.2.1 := Poly.var
  have b : Poly Ω fun q => q.1.2.1 := Poly.var.weaken
  exact (periodProduct_poly hT.weaken.weaken (hx.weaken.weaken.app a) (hy.weaken.weaken.app a)).app b

/-- Compute the exceptional direction and its value by a single rational
block solve, followed by scalar period arithmetic. -/
noncomputable def writtenImprovementAxis {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (P : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (χ : Fin r → Fin n → ℚ) :
    (Fin r → Fin n → ℚ) × (Fin n → ℚ) :=
  let z := periodSolve T P (Function.uncurry χ)
  let y := Function.curry z
  let b := periodInverse T (periodDotProduct T χ y)
  (fun i => periodProduct T b (y i), b)

theorem writtenImprovementAxis_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {P : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {χ : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hP : Poly Γ P) (hχ : Poly Γ χ) :
    Poly Γ fun i => writtenImprovementAxis (T i) (P i) (χ i) := by
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  have unc : Poly Γ fun i => Function.uncurry (χ i) :=
    Poly.lam (er.prod en) ((hχ.weaken.app Poly.var.fst).app Poly.var.snd)
  have z := periodSolve_poly en er hT hP unc
  have y : Poly Γ fun i => Function.curry (periodSolve (T i) (P i) (Function.uncurry (χ i))) :=
    Poly.lam er (Poly.lam en.weaken (z.weaken.weaken.app (Poly.var.weaken.mk Poly.var)))
  have b := periodInverse_poly hT (periodDotProduct_poly hn hr hT hχ y)
  let Δ := Γ.all fun i => Fin (r i)
  have a : Poly Δ fun q => q.2.1 := Poly.var
  let axis (i : Γ.ι) (a : Fin (r i)) :=
    periodProduct (T i) (periodInverse (T i)
      (periodDotProduct (T i) (χ i) (Function.curry (periodSolve (T i) (P i) (Function.uncurry (χ i))))))
      (Function.curry (periodSolve (T i) (P i) (Function.uncurry (χ i))) a)
  have u : Poly Γ axis := Poly.lam (f := axis) er
    (periodProduct_poly (Γ := Δ) hT.weaken b.weaken (y.weaken.app a))
  exact u.mk b

theorem decode_periodDotProduct_of_table {n r : ℕ} {F : Type} [Field F] [Algebra ℚ F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (x y : Fin r → Fin n → ℚ) :
    θ.equivFun.symm (periodDotProduct T x y) =
      (fun j => θ.equivFun.symm (x j)) ⬝ᵥ (fun j => θ.equivFun.symm (y j)) := by
  unfold periodDotProduct dotProduct
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => decode_periodProduct_of_table hT (x i) (y i)

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

theorem decode_periodDotProduct (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ E θ A)
    (size : ∀ i, (A i).card = finrank E K) (x y : Fin r → Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    θ.equivFun.symm (periodDotProduct T x y) =
      (fun j => θ.equivFun.symm (x j)) ⬝ᵥ (fun j => θ.equivFun.symm (y j)) :=
  decode_periodDotProduct_of_table (periodMultiplicationTable_eq hz pres size) x y

set_option maxHeartbeats 1200000 in
theorem writtenImprovementAxis_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ E θ A)
    (size : ∀ i, (A i).card = finrank E K) (P : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (χ : Fin r → Fin n → ℚ) {v : Place E} :
    let B := P.map θ.equivFun.symm
    let z := fun a => θ.equivFun.symm (χ a)
    (B.map v).PosDef → z ≠ 0 →
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let result := writtenImprovementAxis T P χ
    (fun a => θ.equivFun.symm (result.1 a)) = axis B z ∧
      θ.equivFun.symm result.2 = axisVal B z := by
  intro B z hB hz₀ T result
  let y := Function.curry (periodSolve T P (Function.uncurry χ))
  let b := periodDotProduct T χ y
  have unit : IsUnit B.det := by
    apply isUnit_iff_ne_zero.2
    intro eq
    have map := RingHom.map_det v B
    change v B.det = (B.map v).det at map
    rw [eq, map_zero] at map
    exact hB.isUnit_det.ne_zero map.symm
  have hy : (fun a => θ.equivFun.symm (y a)) = B⁻¹ *ᵥ z :=
    periodSolve_eq hz pres size P (Function.uncurry χ) unit
  have hb : θ.equivFun.symm b = z ⬝ᵥ B⁻¹ *ᵥ z := (decode_periodDotProduct hz pres size χ y).trans
    (congrArg (fun w => z ⬝ᵥ w) hy)
  have positive := dual_pos hB (mt (atPlace_eq_zero v).1 hz₀)
  have nz : b ≠ 0 := by
    intro eq
    have mapEq := congrArg v hb
    rw [eq, map_zero, map_zero, QL.map_form, ← Matrix.inv_map_ringHom] at mapEq
    exact positive.ne' mapEq.symm
  have hi := decode_periodInverse hz pres size b nz
  constructor
  · funext a
    change θ.equivFun.symm (periodProduct T (periodInverse T b) (y a)) = (axis B z) a
    rw [decode_periodProduct hz pres size, hi, hb, congrFun hy a]
    rfl
  · change θ.equivFun.symm (periodInverse T b) = axisVal B z
    rw [hi, hb]
    apply v.injective
    rw [map_inv₀, QL.map_form, ← Matrix.inv_map_ringHom, map_axisVal]
    exact (axisVal_eq hB (mt (atPlace_eq_zero v).1 hz₀)).symm

end PrimeFiltration.OneField
