import PrimeFiltration.PrimePowerTowerLine
import PrimeFiltration.PrimePowerFrameInverse
import PrimeFiltration.PeriodImprovementWrittenShear
import PrimeFiltration.PrimePowerCovariance

namespace PrimeFiltration

open QL QL.Descent Matrix Module NumberField OneField
open scoped MatrixOrder

variable {n r : ℕ}

noncomputable def primePowerWrittenAxis {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (P : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (χ : Fin r → Fin n → ℚ) :
    (Fin r → Fin n → ℚ) × (Fin n → ℚ) :=
  let z := periodSolve T P (Function.uncurry χ)
  let y := Function.curry z
  let b := primePowerInverse T (periodDotProduct T χ y)
  (fun i => periodProduct T b (y i), b)

theorem primePowerWrittenAxis_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {P : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {χ : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hP : Poly Γ P) (hχ : Poly Γ χ) :
    Poly Γ fun i => primePowerWrittenAxis (T i) (P i) (χ i) := by
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  have unc : Poly Γ fun i => Function.uncurry (χ i) :=
    Poly.lam (er.prod en) ((hχ.weaken.app Poly.var.fst).app Poly.var.snd)
  have z := periodSolve_poly en er hT hP unc
  have y : Poly Γ fun i => Function.curry (periodSolve (T i) (P i) (Function.uncurry (χ i))) :=
    Poly.lam er (Poly.lam en.weaken (z.weaken.weaken.app (Poly.var.weaken.mk Poly.var)))
  have b := primePowerInverse_poly hn hT (periodDotProduct_poly hn hr hT hχ y)
  let Δ := Γ.all fun i => Fin (r i)
  have a : Poly Δ fun q => q.2.1 := Poly.var
  let axis (i : Γ.ι) (a : Fin (r i)) :=
    periodProduct (T i) (primePowerInverse (T i)
      (periodDotProduct (T i) (χ i) (Function.curry (periodSolve (T i) (P i) (Function.uncurry (χ i))))))
      (Function.curry (periodSolve (T i) (P i) (Function.uncurry (χ i))) a)
  have u : Poly Γ axis := Poly.lam (f := axis) er
    (periodProduct_poly (Γ := Δ) hT.weaken b.weaken (y.weaken.app a))
  exact u.mk b

theorem primePowerWrittenAxis_eq {n r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (P : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (χ : Fin r → Fin n → ℚ) {v : Place F} :
    let B := P.map θ.equivFun.symm
    let z := fun a => θ.equivFun.symm (χ a)
    (B.map v).PosDef → z ≠ 0 →
    let result := primePowerWrittenAxis T P χ
    (fun a => θ.equivFun.symm (result.1 a)) = axis B z ∧
      θ.equivFun.symm result.2 = axisVal B z := by
  intro B z hB hz₀ result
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
    primePowerSolve_eq hT P (Function.uncurry χ) unit
  have hb : θ.equivFun.symm b = z ⬝ᵥ B⁻¹ *ᵥ z := (decode_periodDotProduct_of_table hT χ y).trans
    (congrArg (fun w => z ⬝ᵥ w) hy)
  have positive := dual_pos hB (mt (atPlace_eq_zero v).1 hz₀)
  have nz : b ≠ 0 := by
    intro eq
    have mapEq := congrArg v hb
    rw [eq, map_zero, map_zero, QL.map_form, ← Matrix.inv_map_ringHom] at mapEq
    exact positive.ne' mapEq.symm
  have hi := primePowerInverse_eq hT hOne b nz
  constructor
  · funext a
    change θ.equivFun.symm (periodProduct T (primePowerInverse T b) (y a)) = (axis B z) a
    rw [decode_periodProduct_of_table hT, hi, hb, congrFun hy a]
    rfl
  · change θ.equivFun.symm (primePowerInverse T b) = axisVal B z
    rw [hi, hb]
    apply v.injective
    rw [map_inv₀, QL.map_form, ← Matrix.inv_map_ringHom, map_axisVal]
    exact (axisVal_eq hB (mt (atPlace_eq_zero v).1 hz₀)).symm

noncomputable def primePowerWrittenShear (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (q G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (χ : Fin r → Fin n → ℚ) :
    let M := Matrix (Fin r) (Fin r) (Fin n → ℚ)
    M × M × (Fin r → Fin n → ℚ) :=
  let B := ((128*p*n : ℕ) : ℚ) • G
  let axis := primePowerWrittenAxis T B χ
  let C := writtenPeriodSquare T χ
  let z : Fin n → ℚ := ((primePowerShearVariance p n : ℚ) • (fun i => (primePowerUnitRow T i : ℚ))) - axis.2
  (q + C, B + writtenPeriodFormScale T z C, axis.1)

theorem primePowerWrittenShear_poly {Γ : Ctx} {p n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {q G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)} {χ : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hp : Poly Γ p) (hT : Poly Γ T)
    (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) :
    Poly Γ fun i => primePowerWrittenShear (p i) (T i) (q i) (G i) (χ i) := by
  have scale : Poly Γ fun i => ((128*p i*n i : ℕ) : ℚ) :=
    (((Poly.const 128).nat_mul hp).nat_mul hn.toPoly).rat_natCast
  have variance : Poly Γ fun i => ((primePowerShearVariance (p i) (n i) : ℕ) : ℚ) :=
    (((Poly.const 256).nat_mul hp).nat_mul hn.toPoly).rat_natCast
  have unit := primePowerUnitRow_poly hn hT
  have hB := periodRationalFormScale_poly hn hr hG scale
  have hA := primePowerWrittenAxis_poly hn hr hT hB hχ
  have hSq := writtenPeriodSquare_poly hr hT hχ
  let Δ := Γ.all fun i => Fin (n i)
  have idx : Poly Δ fun q => q.2.1 := Poly.var
  have hZ := Poly.lam (f := fun i a =>
    (primePowerShearVariance (p i) (n i) : ℚ) * (primePowerUnitRow (T i) a : ℚ) -
      (primePowerWrittenAxis (T i) (((128*p i*n i : ℕ) : ℚ) • G i) (χ i)).2 a)
    (PolyEnum.fin hn) ((variance.weaken.rat_mul (unit.weaken.app idx).rat_intCast).rat_sub (hA.snd.weaken.app idx))
  exact (periodWrittenFormAdd_poly hn hr hq hSq).mk
    ((periodWrittenFormAdd_poly hn hr hB (writtenPeriodFormScale_poly hr hT hZ hSq)).mk hA.fst)

set_option maxHeartbeats 1400000 in
theorem primePowerWrittenShear_eq {n r p : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (p0 : 0 < p)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (q G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (χ : Fin r → Fin n → ℚ) (v : Place E)
    (pos : ((G.map θ.equivFun.symm).map v).PosDef) (nz : (fun i => θ.equivFun.symm (χ i)) ≠ 0) :
    let data := primePowerWrittenShear p T q G χ
    let chi := fun i => θ.equivFun.symm (χ i)
    let g := G.map θ.equivFun.symm
    data.1.map θ.equivFun.symm = q.map θ.equivFun.symm + sqf chi ∧
    data.2.1.map θ.equivFun.symm = primePowerShearWidth p g chi ∧
    (fun i => θ.equivFun.symm (data.2.2 i)) = axis (primePowerShearBase p g) chi := by
  intro data chi g
  let B := ((128*p*n : ℕ) : ℚ) • G
  let P := primePowerShearBase p g
  let a := primePowerWrittenAxis T B χ
  let c := writtenPeriodSquare T χ
  let z : Fin n → ℚ := ((primePowerShearVariance p n : ℚ) • (fun i => (primePowerUnitRow T i : ℚ))) - a.2
  have degree : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have hB : B.map θ.equivFun.symm = P := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm (((128*p*n : ℕ) : ℚ) • G i j) =
      (((128*p : ℕ) : E) * (finrank ℚ E : E)) * θ.equivFun.symm (G i j)
    rw [map_smul, Rat.smul_def, Rat.cast_natCast, Nat.cast_mul, degree]
  have posB : ((B.map θ.equivFun.symm).map v).PosDef := by
    rw [hB, primePowerShearBase_map]
    exact pos.smul (by have := finrank_pos (R := ℚ) (M := E); positivity)
  obtain ⟨ax, axVal⟩ := primePowerWrittenAxis_eq hT hOne B χ (v := v) posB nz
  change (fun i => θ.equivFun.symm (a.1 i)) = axis (B.map θ.equivFun.symm) chi at ax
  change θ.equivFun.symm a.2 = axisVal (B.map θ.equivFun.symm) chi at axVal
  rw [hB] at ax axVal
  have sq (i j : Fin r) : θ.equivFun.symm (c i j) = chi i * chi j :=
    decode_periodProduct_of_table hT (χ i) (χ j)
  have σ : θ.equivFun.symm z = (primePowerShearVariance p (finrank ℚ E) : E) - axisVal P chi := by
    unfold z
    rw [map_sub, map_smul, hOne, Rat.smul_def, Rat.cast_natCast, mul_one, degree, axVal]
  refine ⟨?_, ?_, ax⟩
  · apply Matrix.ext
    intro i j
    change θ.equivFun.symm (q i j + c i j) = θ.equivFun.symm (q i j) + chi i * chi j
    rw [map_add, sq]
  · apply Matrix.ext
    intro i j
    change θ.equivFun.symm (B i j + periodProduct T z (c i j)) =
      P i j + ((primePowerShearVariance p (finrank ℚ E) : E) - axisVal P chi) * (chi i * chi j)
    rw [map_add, decode_periodProduct_of_table hT, σ, sq]
    exact congrArg (fun b => b + _) (congrFun₂ hB i j)

end PrimeFiltration
