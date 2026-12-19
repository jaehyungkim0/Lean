import PrimeFiltration.PeriodQuadricForms
import PrimeFiltration.PeriodQuadricShapeData

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField

variable {n r δ g j : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

/-- Rational coefficients of the intrinsic, undilated component lift. -/
noncomputable def rationalTableauComponentLift {kDim : ℕ} (a : AlphaEven hg (2*j))
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin kDim ≃ SST a.1.nu) :
    Fin r → Fin r → Fin kDim → ℚ :=
  fun i l k => ssMap a.1.R (f k) (e i, e l)

/-- The exact accumulated low-order rounding error in period coordinates. -/
noncomputable def writtenQuadricLowError
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (Y : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (χ : WrittenTableauFunctionals n s) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  let L a := rationalTableauRoundingTheta a e (f a)
  let P a := rationalTableauRoundingComp a e (f a)
  ∑ a ∈ B, periodRoundingLift (rationalTableauComponentLift a e (f a))
    ((2 : ℚ) • (χ a - writtenFilteredCenter B Y L P χ a))

set_option maxHeartbeats 1200000 in
theorem writtenQuadricLowError_eq {E : Type} [Field E] [NumberField E] [Part3.Apps] [Pow2Rule]
    (U : LatData E (Fin δ)) (θ : Basis (Fin n) ℚ E)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (Y : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (X : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) E)
    (written : Y.map θ.equivFun.symm = X.submatrix e e) (χ : WrittenTableauFunctionals n s) :
    let C := calculus U hg j
    let χ₀ := fun a i => θ.equivFun.symm (χ a ((f a).symm i))
    (writtenQuadricLowError e f B Y χ).map θ.equivFun.symm = (C.fil.error B X χ₀).submatrix e e := by
  let C := calculus U hg j
  let L a := rationalTableauRoundingTheta a e (f a)
  let P a := rationalTableauRoundingComp a e (f a)
  let χ₀ := fun a i => θ.equivFun.symm (χ a ((f a).symm i))
  let err (a : AlphaEven hg (2*j)) :=
    (2 : ℚ) • (χ a - writtenFilteredCenter B Y L P χ a)
  apply Matrix.ext
  intro i l
  change θ.equivFun.symm ((∑ a ∈ B, periodRoundingLift (rationalTableauComponentLift a e (f a)) (err a)) i l) =
    (∑ a ∈ B, C.fil.lift a ((2 : E) • χ₀ a - C.fil.center B X χ₀ a)) (e i) (e l)
  simp only [Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have first := congrFun₂ (decode_periodRoundingLift θ (rationalTableauComponentLift a e (f a)) (err a)) i l
  refine first.trans ?_
  change (∑ k, (ssMap a.1.R (f a k) (e i,e l) : E) * θ.equivFun.symm (err a k)) =
    ∑ t, ((2 : E) * χ₀ a t - C.fil.center B X χ₀ a t) * (ssMap a.1.R t (e i,e l) : E)
  rw [← (f a).sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  congr 1
  change θ.equivFun.symm ((2 : ℚ) • (χ a k - writtenFilteredCenter B Y L P χ a k)) =
    2 * θ.equivFun.symm (χ a ((f a).symm (f a k))) - C.fil.center B X χ₀ a (f a k)
  rw [map_smul, map_sub, Rat.smul_def, (f a).symm_apply_apply]
  have center := writtenTableauRoundingCenter_eq U θ e f B Y X written χ a k
  change θ.equivFun.symm (writtenFilteredCenter B Y L P χ a k) =
    (2⁻¹ : E) * C.fil.center B X χ₀ a (f a k) at center
  rw [center]
  push_cast
  ring

/-- Assemble the three written matrices passed to the high-order routine. -/
noncomputable def writtenQuadricLowData
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (lam : ℚ) (Q Ψ : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (χ : WrittenTableauFunctionals n s) :
    let M := Matrix (Fin r) (Fin r) (Fin n → ℚ)
    M × M × M :=
  let B := writtenQuadricLowSet hg j
  let X := lam • (Q-Ψ)
  (writtenTableauRounded e f B χ, lam • Ψ, lam • Q + writtenQuadricLowError e f B X χ)


theorem decodeTableauForm_of_matrix {E J : Type} [Field E] [NumberField E]
    (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ J) {W : Matrix (Fin r) (Fin r) (Fin n → ℚ)}
    {X : Matrix J J E} (h : W.map θ.equivFun.symm = X.submatrix e e) :
    decodeTableauForm θ e W = X := by
  apply Matrix.ext
  intro a b
  have eq := congrFun₂ h (e.symm a) (e.symm b)
  change θ.equivFun.symm (W (e.symm a) (e.symm b)) = X a b
  simpa only [Matrix.map_apply, Matrix.submatrix_apply, e.apply_symm_apply] using eq

theorem writtenQuadricVanishing_eq {E : Type} [Field E] [NumberField E]
    (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ SST ((2*j) • ω δ g))
    {q w : Matrix (Fin r) (Fin r) (Fin n → ℚ)}
    {Q Ψ : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) E}
    (hq : q.map θ.equivFun.symm = Q.submatrix e e)
    (hw : w.map θ.equivFun.symm = Ψ.submatrix e e) (lam : ℚ) :
    (lam • (q - w)).map θ.equivFun.symm = ((lam : E) • (Q - Ψ)).submatrix e e := by
  apply Matrix.ext
  intro a b
  change θ.equivFun.symm (lam • (q a b - w a b)) = (lam : E) * (Q (e a) (e b) - Ψ (e a) (e b))
  rw [map_smul, map_sub, Rat.smul_def]
  exact congrArg _ (congrArg₂ (· - ·) (congrFun₂ hq a b) (congrFun₂ hw a b))

set_option maxHeartbeats 1250000 in
theorem writtenQuadricLowData_eq {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (θ : Basis (Fin n) ℚ E) (U : LatData E (Fin δ)) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (lam I : ℚ) (χ : SST ((2*j) • ω δ g) → E)
    (q w : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (η : WrittenTableauFunctionals n s) :
    let C := calculus U hg j
    let ψ := periodQuadricPsi I χ
    let B := periodQuadricLowSet C
    let z := fun a i => θ.equivFun.symm (η a ((f a).symm i))
    let F := C.fil.rounded B z
    let Ψ := (lam : E) • sqf ψ
    let X := C.fil.error B (periodQuadricVanishing C I lam χ) z
    let K := (lam : E) • C.Q ψ + X
    q.map θ.equivFun.symm = (C.Q ψ).submatrix e e →
    w.map θ.equivFun.symm = (sqf ψ).submatrix e e →
    let d := writtenQuadricLowData e f lam q w η
    decodeTableauForm θ e d.1 = F ∧ decodeTableauForm θ e d.2.1 = Ψ ∧
    decodeTableauForm θ e d.2.2 = K := by
  intro C ψ B z F Ψ X K hq hw d
  have bEq : writtenQuadricLowSet hg j = B := writtenQuadricLowSet_eq U hg hj
  have rounded := writtenTableauRounded_eq U θ e f (writtenQuadricLowSet hg j) η
  have vanish := writtenQuadricVanishing_eq θ e hq hw lam
  have error := writtenQuadricLowError_eq U θ e f (writtenQuadricLowSet hg j) (lam • (q-w))
    (periodQuadricVanishing C I lam χ) vanish η
  refine ⟨decodeTableauForm_of_matrix θ e ?_, decodeTableauForm_of_matrix θ e ?_,
    decodeTableauForm_of_matrix θ e ?_⟩
  · change (writtenTableauRounded e f (writtenQuadricLowSet hg j) η).map θ.equivFun.symm =
      (C.fil.rounded B z).submatrix e e
    exact rounded.trans (congrArg (fun B' => (C.fil.rounded B' z).submatrix e e) bEq)
  · apply Matrix.ext
    intro a b
    change θ.equivFun.symm (lam • w a b) = (lam : E) * (sqf ψ) (e a) (e b)
    rw [map_smul, Rat.smul_def]
    exact congrArg _ (congrFun₂ hw a b)
  · apply Matrix.ext
    intro a b
    change θ.equivFun.symm (lam • q a b +
      writtenQuadricLowError e f (writtenQuadricLowSet hg j) (lam • (q-w)) η a b) =
        (lam : E) * C.Q ψ (e a) (e b) + X (e a) (e b)
    rw [map_add, map_smul, Rat.smul_def]
    have main : θ.equivFun.symm (q a b) = C.Q ψ (e a) (e b) := congrFun₂ hq a b
    have tail : θ.equivFun.symm
        (writtenQuadricLowError e f (writtenQuadricLowSet hg j) (lam • (q-w)) η a b) =
      X (e a) (e b) := (congrFun₂ error a b).trans
        (congrArg (fun B' => C.fil.error B' (periodQuadricVanishing C I lam χ) z (e a) (e b)) bEq)
    rw [main, tail]

end PrimeFiltration.OneField
