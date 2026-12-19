import PrimeFiltration.PeriodImprovementPlaneForm

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Descent Matrix NumberField Module

/-- Written pullback of a plane form along `(ξ,χ)`. -/
def writtenPlanePullback {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) (ξ χ : Fin r → Fin n → ℚ) :
    WrittenCovariance (n := n) (r := r) :=
  let W := ![ξ, χ]
  Matrix.of fun i j =>
    let term (a b : Fin 2) := periodProduct T (W a i) (periodProduct T (H a b) (W b j))
    (term 0 0 + term 0 1) + (term 1 0 + term 1 1)

/-- The majorant before normalization in the successful form branch. -/
def writtenImprovementMajorant {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (Θ : ℕ) (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) (S : WrittenImprovementSample n r)
    (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) :
    WrittenCovariance (n := n) (r := r) × WrittenCovariance (n := n) (r := r) × ℚ :=
  let R : ℚ := (Θ : ℚ)^11
  let a : ℚ := 3/2*a₀*(Θ : ℚ)^4
  let lam :=  periodQuadricLevel Θ s
  let y := 3*R*(Θ : ℚ)^2*lam
  (q + writtenPlanePullback T H S.1 χ,
    (3 : ℚ) • G + (3*a*R) • writtenPeriodSquare T S.2.1 +
      (3*a/R) • writtenPeriodSquare T χ, 3*((Θ : ℚ)*lam) + 3*a*y)

theorem writtenPlanePullback_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {H : ∀ i, Matrix (Fin 2) (Fin 2) (Fin (n i) → ℚ)} {ξ χ : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T)
    (hH : Poly Γ H) (hξ : Poly Γ ξ) (hχ : Poly Γ χ) :
    Poly Γ fun i => writtenPlanePullback (T i) (H i) (ξ i) (χ i) := by
  let er := PolyEnum.fin hr
  let en := PolyEnum.fin hn
  have W := hξ.vecCons (hχ.vecCons Poly.vecEmpty)
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam en.weaken.weaken
  let Δ := (((Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)).all fun q => Fin (n q.1.1))
  have i : Poly Δ fun k => k.1.1.2.1 := Poly.var.weaken.weaken
  have j : Poly Δ fun k => k.1.2.1 := Poly.var.weaken
  have entry : Poly Δ fun k => k.2.1 := Poly.var
  let V : Poly Δ fun k => ![ξ k.1.1.1, χ k.1.1.1] := W.weaken.weaken.weaken
  let tab : Poly Δ fun k => T k.1.1.1 := hT.weaken.weaken.weaken
  have term (a b : Fin 2) := (periodProduct_poly tab ((V.app (Poly.const a)).app i)
    (periodProduct_poly tab ((hH.weaken.weaken.weaken.app (Poly.const a)).app (Poly.const b))
      ((V.app (Poly.const b)).app j))).app entry
  exact ((term 0 0).rat_add (term 0 1)).rat_add ((term 1 0).rat_add (term 1 1))

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

theorem writtenPlanePullback_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) (ξ χ : Fin r → Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let W : Matrix (Fin 2) (Fin r) E := .of ![fun i => θ.equivFun.symm (ξ i), fun i => θ.equivFun.symm (χ i)]
    (writtenPlanePullback T H ξ χ).map θ.equivFun.symm = Wᵀ * (H.map θ.equivFun.symm) * W := by
  intro T W
  apply Matrix.ext
  intro i j
  have decode (a b : Fin 2) :
      θ.equivFun.symm (periodProduct T (![ξ, χ] a i) (periodProduct T (H a b) (![ξ, χ] b j))) =
        W a i * (θ.equivFun.symm (H a b) * W b j) := by
    have entry (c : Fin 2) (k : Fin r) : θ.equivFun.symm (![ξ, χ] c k) = W c k := by
      fin_cases c <;> rfl
    exact (decode_periodProduct hz pres size _ _).trans
      (congrArg₂ (· * ·) (entry a i) ((decode_periodProduct hz pres size _ _).trans (congrArg _ (entry b j))))
  change θ.equivFun.symm ((periodProduct T _ (periodProduct T (H 0 0) _) +
      periodProduct T _ (periodProduct T (H 0 1) _)) +
      (periodProduct T _ (periodProduct T (H 1 0) _) + periodProduct T _ (periodProduct T (H 1 1) _))) = _
  rw [map_add, map_add, map_add, decode 0 0, decode 0 1, decode 1 0, decode 1 1]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.map_apply]
  ring

end PrimeFiltration.OneField
