import PrimeFiltration.PeriodQuadricFlagFunctional
import PrimeFiltration.PeriodQuadricInput
import PrimeFiltration.PeriodRationalPullback

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField
open scoped Kronecker

variable {n r u δ g j : ℕ}

/-- The reference form and square of the normalized rounded functional,
written in the upper Weyl module. -/
noncomputable def writtenQuadricForms
    (T : Fin n → Fin n → Fin n → ℚ) (B : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (I : ℚ) (χ : Fin r → Fin n → ℚ) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) × Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  let A := writtenTableauInclusion e f
  let ψ := (1/I : ℚ) • χ
  let δ := ψ - writtenTableauPsiZero A B
  let H := B + periodRoundingLift (rationalTableauFlagLift e f) δ
  let Q : Matrix (Fin (u*u)) (Fin (u*u)) (Fin n → ℚ) := fun i l =>
    let a := finProdFinEquiv.symm i
    let b := finProdFinEquiv.symm l
    periodProduct T (H a.1 b.1) (H a.2 b.2)
  let inc := A.submatrix finProdFinEquiv.symm id
  (periodRationalPullback Q inc inc, fun a b => periodProduct T (ψ a) (ψ b))

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1600000 in
theorem writtenQuadricForms_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ E θ A)
    (size : ∀ i, (A i).card = finrank E K) (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (B : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (metric : B.map θ.equivFun.symm = (calculus U hg j).L'.T.submatrix f f)
    (I : ℚ) (χ : Fin r → Fin n → ℚ) :
    let C := calculus U hg j
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let forms := writtenQuadricForms T B e f I χ
    let ψ := periodQuadricPsi I (fun t => θ.equivFun.symm (χ (e.symm t)))
    forms.1.map θ.equivFun.symm = (C.Q ψ).submatrix e e ∧
      forms.2.map θ.equivFun.symm = (sqf ψ).submatrix e e := by
  let C := calculus U hg j
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let P := writtenTableauInclusion e f
  let ψ := periodQuadricPsi I (fun t => θ.equivFun.symm (χ (e.symm t)))
  let z := (1/I : ℚ) • χ
  let d := z - writtenTableauPsiZero P B
  let H := B + periodRoundingLift (rationalTableauFlagLift e f) d
  let G : Matrix (Fin (u*u)) (Fin (u*u)) (Fin n → ℚ) := fun i l =>
    let a := finProdFinEquiv.symm i
    let b := finProdFinEquiv.symm l
    periodProduct T (H a.1 b.1) (H a.2 b.2)
  let f₂ := finProdFinEquiv.symm.trans (f.prodCongr f)
  let inc := P.submatrix finProdFinEquiv.symm id
  have hz₀ (a : Fin r) : θ.equivFun.symm (z a) = ψ (e a) := by
    change θ.equivFun.symm ((1/I : ℚ) • χ a) =
      ((1/I : ℚ) : E) * θ.equivFun.symm (χ (e.symm (e a)))
    rw [map_smul, Rat.smul_def, e.symm_apply_apply]
  have hd : (fun a => θ.equivFun.symm (d a)) ∘ e.symm = ψ - C.psi₀ := by
    funext a
    change θ.equivFun.symm (z (e.symm a) - writtenTableauPsiZero P B (e.symm a)) = ψ a - C.psi₀ a
    rw [map_sub, hz₀, writtenTableauPsiZero_eq U hg θ e f B metric, e.apply_symm_apply]
  have hH : H.map θ.equivFun.symm = (C.Tpsi ψ).submatrix f f := by
    apply Matrix.ext
    intro a b
    change θ.equivFun.symm (B a b + periodRoundingLift (rationalTableauFlagLift e f) d a b) =
      C.L'.T (f a) (f b) + C.lift₀ (ψ - C.psi₀) (f a) (f b)
    rw [map_add]
    congr 1
    · exact congrFun₂ metric a b
    · have lift := congrFun₂ (decode_periodRoundingLift θ (rationalTableauFlagLift e f) d) a b
      refine lift.trans ?_
      exact (rationalTableauFlagLift_eq U hg e f (fun a => θ.equivFun.symm (d a)) a b).symm.trans
        (by change C.lift₀ ((fun a => θ.equivFun.symm (d a)) ∘ e.symm) (f a) (f b) = _; rw [hd])
  have hG : G.map θ.equivFun.symm = (C.Tpsi ψ ⊗ₖ C.Tpsi ψ).submatrix f₂ f₂ := by
    apply Matrix.ext
    intro a b
    change θ.equivFun.symm (periodProduct T (H (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1)
        (H (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2)) =
      C.Tpsi ψ (f (finProdFinEquiv.symm a).1) (f (finProdFinEquiv.symm b).1) *
        C.Tpsi ψ (f (finProdFinEquiv.symm a).2) (f (finProdFinEquiv.symm b).2)
    rw [decode_periodProduct hz pres size]
    exact congrArg₂ (· * ·) (congrFun₂ hH _ _) (congrFun₂ hH _ _)
  have hInc : inc.map (Rat.cast : ℚ → E) = C.incl.submatrix f₂ e := by
    apply Matrix.ext
    intro a b
    change ((Int.cast ((incl δ g j) (f₂ a) (e b)) : ℚ) : E) = (Int.cast _ : E)
    simp
  change (periodRationalPullback G inc inc).map θ.equivFun.symm = (C.Q ψ).submatrix e e ∧ _
  constructor
  · rw [periodRationalPullback_eq, hG, hInc, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
    rfl
  · apply Matrix.ext
    intro a b
    change θ.equivFun.symm (periodProduct T (z a) (z b)) = (sqf ψ) (e a) (e b)
    rw [decode_periodProduct hz pres size, hz₀, hz₀]
    rfl

end PrimeFiltration.OneField
