import PrimeFiltration.PeriodImprovementWrittenAxis
import PrimeFiltration.PeriodImprovementSamplerValid
import PrimeFiltration.PeriodQuadricFormsCost

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix Module NumberField
open scoped MatrixOrder

variable {n r : ℕ}

def writtenPeriodSquare (T : Fin n → Fin n → Fin n → ℚ) (χ : Fin r → Fin n → ℚ) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  fun i j => periodProduct T (χ i) (χ j)

def writtenPeriodFormScale (T : Fin n → Fin n → Fin n → ℚ) (c : Fin n → ℚ)
    (G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  fun i j => periodProduct T c (G i j)

/-- Exact rational data for the improvement Gaussian and the exceptional
direction used to reduce its answer. -/
noncomputable def writtenImprovementShear (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (q G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (χ : Fin r → Fin n → ℚ) :
    let M := Matrix (Fin r) (Fin r) (Fin n → ℚ)
    M × M × (Fin r → Fin n → ℚ) :=
  let B := ((128*p^2*n : ℕ) : ℚ) • G
  let axis := writtenImprovementAxis T B χ
  let C := writtenPeriodSquare T χ
  let z : Fin n → ℚ := (fun _ => -((periodShearVariance p n : ℕ) : ℚ)) - axis.2
  (q + C, B + writtenPeriodFormScale T z C, axis.1)

theorem writtenPeriodSquare_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {χ : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hr : PolyU Γ r) (hT : Poly Γ T) (hχ : Poly Γ χ) : Poly Γ fun i => writtenPeriodSquare (T i) (χ i) := by
  let er := PolyEnum.fin hr
  let Δ := (Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)
  have a : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have b : Poly Δ fun q => q.2.1 := Poly.var
  apply Poly.lam er
  apply Poly.lam er.weaken
  exact periodProduct_poly hT.weaken.weaken (hχ.weaken.weaken.app a) (hχ.weaken.weaken.app b)

theorem writtenPeriodFormScale_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {c : ∀ i, Fin (n i) → ℚ}
    {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hr : PolyU Γ r) (hT : Poly Γ T) (hc : Poly Γ c) (hG : Poly Γ G) :
    Poly Γ fun i => writtenPeriodFormScale (T i) (c i) (G i) := by
  let er := PolyEnum.fin hr
  let Δ := (Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)
  have a : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have b : Poly Δ fun q => q.2.1 := Poly.var
  apply Poly.lam er
  apply Poly.lam er.weaken
  exact periodProduct_poly hT.weaken.weaken hc.weaken.weaken ((hG.weaken.weaken.app a).app b)

theorem writtenImprovementShear_poly {Γ : Ctx} {p n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {q G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)} {χ : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hp : Poly Γ p) (hT : Poly Γ T)
    (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) :
    Poly Γ fun i => writtenImprovementShear (p i) (T i) (q i) (G i) (χ i) := by
  have scale : Poly Γ fun i => ((128*p i^2*n i : ℕ) : ℚ) :=
    (((Poly.const 128).nat_mul (hp.nat_pow (Poly.un_const 2))).nat_mul hn.toPoly).rat_natCast
  have variance : Poly Γ fun i => -((periodShearVariance (p i) (n i) : ℕ) : ℚ) :=
    (((Poly.const 256).nat_mul (hp.nat_pow (Poly.un_const 2))).nat_mul hn.toPoly).rat_natCast.rat_neg
  have hB := periodRationalFormScale_poly hn hr hG scale
  have hA := writtenImprovementAxis_poly hn hr hT hB hχ
  have hSq := writtenPeriodSquare_poly hr hT hχ
  let Δ := Γ.all fun i => Fin (n i)
  have idx : Poly Δ fun q => q.2.1 := Poly.var
  have hZ := Poly.lam (f := fun i a =>
    -((periodShearVariance (p i) (n i) : ℕ) : ℚ) -
      (writtenImprovementAxis (T i) (((128*p i^2*n i : ℕ) : ℚ) • G i) (χ i)).2 a)
    (PolyEnum.fin hn) (variance.weaken.rat_sub (hA.snd.weaken.app idx))
  exact (periodWrittenFormAdd_poly hn hr hq hSq).mk
    ((periodWrittenFormAdd_poly hn hr hB (writtenPeriodFormScale_poly hr hT hZ hSq)).mk hA.fst)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1200000 in
theorem writtenImprovementShear_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ E θ A)
    (size : ∀ i, (A i).card = finrank E K)
    (q G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (χ : Fin r → Fin n → ℚ) (v : Place E)
    (pos : ((G.map θ.equivFun.symm).map v).PosDef) (nz : (fun i => θ.equivFun.symm (χ i)) ≠ 0) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let data := writtenImprovementShear p T q G χ
    let chi := fun i => θ.equivFun.symm (χ i)
    let g := G.map θ.equivFun.symm
    data.1.map θ.equivFun.symm = q.map θ.equivFun.symm + sqf chi ∧
    data.2.1.map θ.equivFun.symm = periodShearWidth p g chi ∧
    (fun i => θ.equivFun.symm (data.2.2 i)) = axis (periodShearBase p g) chi := by
  intro T data chi g
  let B := ((128*p^2*n : ℕ) : ℚ) • G
  let P := periodShearBase p g
  let a := writtenImprovementAxis T B χ
  let c := writtenPeriodSquare T χ
  let z : Fin n → ℚ := (fun _ => -((periodShearVariance p n : ℕ) : ℚ)) - a.2
  have degree : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have hB : B.map θ.equivFun.symm = P := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm (((128*p^2*n : ℕ) : ℚ) • G i j) =
      (((128*p^2 : ℕ) : E) * (finrank ℚ E : E)) * θ.equivFun.symm (G i j)
    rw [map_smul, Rat.smul_def, Rat.cast_natCast, Nat.cast_mul, degree]
  have posB : ((B.map θ.equivFun.symm).map v).PosDef := by
    rw [hB, periodShearBase_map]
    exact pos.smul (by have := (Fact.out : p.Prime).pos; have := finrank_pos (R := ℚ) (M := E); positivity)
  obtain ⟨ax, axVal⟩ := writtenImprovementAxis_eq hz pres size B χ (v := v) posB nz
  change (fun i => θ.equivFun.symm (a.1 i)) = axis (B.map θ.equivFun.symm) chi at ax
  change θ.equivFun.symm a.2 = axisVal (B.map θ.equivFun.symm) chi at axVal
  rw [hB] at ax axVal
  have sq (i j : Fin r) : θ.equivFun.symm (c i j) = chi i * chi j :=
    decode_periodProduct hz pres size (χ i) (χ j)
  have σ : θ.equivFun.symm z = (periodShearVariance p (finrank ℚ E) : E) - axisVal P chi := by
    let w := periodShearVariance p n
    have eq : (fun _ : Fin n => -((w : ℕ) : ℚ)) = (w : ℚ) • (fun _ => (-1 : ℚ)) := by
      funext i
      simp
    change θ.equivFun.symm ((fun _ : Fin n => -((w : ℕ) : ℚ)) - a.2) = _
    rw [map_sub, eq, map_smul, decode_periodOne hz pres, Rat.smul_def, Rat.cast_natCast, mul_one, degree, axVal]
  refine ⟨?_, ?_, ax⟩
  · apply Matrix.ext
    intro i j
    change θ.equivFun.symm (q i j + c i j) = θ.equivFun.symm (q i j) + chi i * chi j
    rw [map_add, sq]
  · apply Matrix.ext
    intro i j
    change θ.equivFun.symm (B i j + periodProduct T z (c i j)) =
      P i j + ((periodShearVariance p (finrank ℚ E) : E) - axisVal P chi) * (chi i * chi j)
    rw [map_add, decode_periodProduct hz pres size, σ, sq]
    exact congrArg (fun b => b + _) (congrFun₂ hB i j)

end PrimeFiltration.OneField
