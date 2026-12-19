import PrimeFiltration.PeriodImprovementPullbackGeometry

namespace PrimeFiltration.OneField

open QL QL.Descent QL.RankTwo Matrix NumberField Module
open scoped MatrixOrder

variable {E I : Type} [Field E] [NumberField E] [IsTotallyReal E] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1800000 in
/-- The intrinsic pullback of an accepted plane reply is a majorized form.
The arithmetic and the trace-majorant argument apply over the presented
totally real field. -/
theorem periodShearForm_majorized {S : NLat E I}
    {q G : Matrix I I E} {χ ξ : I → E} {t : E} {r c a y z b s : ℚ}
    (hr : 0 < r) (ha : 1 ≤ a) (hy : 0 < y) (hz : 0 < z)
    (hc : 0 ≤ c) (coef : c ≤ 2/9*(1/r)) (norm : r*y^2+z^2/r ≤ b)
    (hval : S.HasIntegralValues q)
    (pos : TotPos (q + (c : E) • sqf χ))
    (trace : S.TraceCond (fun v => (q + (c : E) • sqf χ).map v) G s)
    (hξ : ∀ v, supFun (S.P v) (atPlace v (ξ-t • χ)) ≤ y)
    (hχ : ∀ v, supFun (S.P v) (atPlace v χ) ≤ z)
    {H : Matrix (Fin 2) (Fin 2) E} (integral : S.HasIntegralValues
      ((periodPlaneMap ξ χ)ᵀ * H * periodPlaneMap ξ χ))
    (lower : TotLe (((2/9 : ℚ) : E) • RankTwo.gram r t) H)
    (upper : TotLe H ((a : E) • RankTwo.gram r t)) :
    let Q := q + (periodPlaneMap ξ χ)ᵀ * H * periodPlaneMap ξ χ
    let D := (3 : E) • G + ((3*a*r : ℚ) : E) • sqf (ξ-t • χ) + ((3*a/r : ℚ) : E) • sqf χ
    S.IsMajorized (⟨Q,D,3*s+3*a*b⟩ : MForm E I) := by
  intro Q D
  let f := periodPlaneMap ξ χ
  let η := ξ-t • χ
  let K := q + (c : E) • sqf χ
  let A := fᵀ * H * f
  let M := fᵀ * RankTwo.gram r t * f
  have rpos : (0 : ℝ) < r := Rat.cast_pos.2 hr
  have apos : 0 < a := one_pos.trans_le ha
  have hM : M = (r : E) • sqf η + ((1/r : ℚ) : E) • sqf χ := periodPlaneMap_gram r t ξ χ
  have low : TotLe ((c : E) • sqf χ) A := by
    have pull : TotLe (((2/9 : ℚ) : E) • M) A := by
      simpa only [A, M, Matrix.mul_smul, Matrix.smul_mul] using lower.pull f
    refine (TotLe.trans ?_ pull)
    rw [hM, smul_add, smul_smul, smul_smul, ← Rat.cast_mul, ← Rat.cast_mul]
    have mul (v : Place E) (x : I → E) (d : ℚ) :
        (((d : E) • sqf x).map v) = (d : ℝ) • sqf (atPlace v x) := by
      rw [QL.map_ratCast_smul, map_sqf]
    intro v
    rw [Matrix.map_add _ (map_add v), mul, mul, mul]
    have sqpos (x : I → ℝ) := (posSemidef_sqf x).nonneg
    exact le_add_of_nonneg_of_le (smul_nonneg (by positivity) (sqpos _))
      (smul_le_smul_of_nonneg_right (Rat.cast_le.2 coef) (sqpos _))
  have high : TotLe A ((a : E) • M) := by
    simpa only [A, M, Matrix.mul_smul, Matrix.smul_mul] using upper.pull f
  have KQ : TotLe K Q := (TotLe.refl _).add low
  have qle : TotLe q K := by
    intro v
    rw [show K = q + (c : E) • sqf χ from rfl, Matrix.map_add _ (map_add v), QL.map_ratCast_smul, map_sqf]
    exact le_add_of_nonneg_right (smul_nonneg (Rat.cast_nonneg.2 hc) (posSemidef_sqf _).nonneg)
  have bound (v : Place E) :
      Q.map v ≤ K.map v + (∑ i : Fin 2, ((![a*r,a/r] i : ℚ) : E) • sqf (![η,χ] i)).map v := by
    change (q+A).map v ≤ _
    rw [Matrix.map_add _ (map_add v)]
    apply add_le_add (qle v)
    apply (high v).trans_eq
    rw [hM, smul_add, smul_smul, smul_smul]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Rat.cast_mul, div_eq_mul_inv, one_mul]
  have sq_le {d e : ℚ} (hd : 0 < d) {w : I → E}
      (hw : ∀ v, supFun (S.P v) (atPlace v w) ≤ e) (v) :
      d * supFun (S.P v) (atPlace v w)^2 ≤ (d*e^2 : ℚ) := by
    push_cast
    gcongr
    exact hw v
  have sum := trace.sum (K := fun v => Q.map v) (fun v => (pos v).posSemidef)
    (Finset.univ : Finset (Fin 2))
    (y := ![η,χ]) (c := ![a*r,a/r]) (s := ![a*r*y^2,a/r*z^2])
    (fun i _ => by fin_cases i <;> (dsimp; positivity))
    (fun i _ => by fin_cases i <;> (dsimp; positivity))
    (fun i _ => by fin_cases i; exacts [sq_le (mul_pos apos hr) hξ, sq_le (div_pos apos hr) hχ])
    bound
  refine ⟨?_, HermitianLattice.isIntegralForm_iff.2 ⟨KQ.totPos pos, ?_⟩⟩
  · simp only [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.cast_ofNat, two_add_one_eq_three] at sum
    have hbound : 3*(s+(a*r*y^2+a/r*z^2)) ≤ 3*s+3*a*b := by
      linear_combination 3*a*norm
    have adjusted := sum.mono (fun _ => le_rfl) (s' := 3*s+3*a*b) hbound
    simpa [D, smul_smul, add_assoc, mul_assoc, mul_div_assoc] using adjusted
  · intro x hx w hw
    change IsIntegral ℤ (x ⬝ᵥ (q+A) *ᵥ w)
    rw [add_mulVec, dotProduct_add]
    exact (hval x hx w hw).add (integral x hx w hw)

end PrimeFiltration.OneField
