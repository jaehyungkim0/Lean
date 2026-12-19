import PrimeFiltration.EmbeddingTrial
import PrimeFiltration.PrimePowerRounding

namespace PrimeFiltration

open QL QL.Descent Module NumberField Matrix Finset ProbabilityTheory OneField
open scoped MatrixOrder

variable {p n m r L s : ℕ} {F : Type} [Field F] [NumberField F] {θ : Basis (Fin n) ℚ F}

private theorem signedPlace_error {m r L s : ℕ} (f : Fin L → Fin r → Fin m → ℚ)
    (exactF : Fin m → Fin L → Fin r → ℝ)
    (bits : Fin s → Fin L → Bool) {e : ℝ}
    (err : ∀ w l j, |(f l j w : ℝ) - exactF w l j| ≤ e)
    (w : Fin m) (i : Fin s) (j : Fin r) :
    |(signedRows f bits i j w : ℝ) - signedFun (exactF w) (bits i) j| ≤ (L : ℝ) * e := by
  simp only [signedRows, signedFun, Rat.cast_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ : Fin L, e := by
      apply Finset.sum_le_sum
      intro l _
      cases bits i l <;> simp only [Bool.false_eq_true, ↓reduceIte, sgn, Rat.cast_neg, neg_mul,
        one_mul] <;> simpa only [neg_sub_neg, abs_sub_comm] using err w l j
    _ = _ := by simp [nsmul_eq_mul]

private theorem periodEvaluation (v : Place F) (c : Fin n → ℚ) :
    v (θ.equivFun.symm c) = ∑ j, (c j : ℝ) * v (θ j) := by
  simp [Basis.equivFun_symm_apply, Algebra.smul_def]

theorem tableEntryMeshError (rowBound : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (p : ℝ))
    (v : Place F) (Q : ℕ) (hQ : 0 < Q) (c : Fin n → ℚ) :
    |v (θ.equivFun.symm (roundedEntry Q c)) - v (θ.equivFun.symm c)| ≤ (p : ℝ)/(2*Q) := by
  have qp : (0 : ℝ) < Q := by exact_mod_cast hQ
  have eval (d : Fin n → ℚ) : v (θ.equivFun.symm d) = ∑ j, (d j : ℝ) * v (θ j) := by
    simp [Basis.equivFun_symm_apply, Algebra.smul_def]
  rw [eval, eval, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j, |(roundedEntry Q c j : ℝ) * v (θ j) - (c j : ℝ) * v (θ j)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ j, (1/(2*(Q : ℝ))) * |v (θ j)| := by
      apply sum_le_sum
      intro j _
      rw [← sub_mul, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have err := (show (|(gridNumerator Q (c j) : ℚ) - Q*c j| : ℝ) ≤ ((1/2 : ℚ) : ℝ) by
        exact_mod_cast gridNumerator_error Q (c j))
      push_cast at err
      simp only [roundedEntry, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      have id : (gridNumerator Q (c j) : ℝ)/Q - c j = (gridNumerator Q (c j)-Q*c j)/Q := by
        field_simp
      rw [id, abs_div, abs_of_pos qp, div_le_iff₀ qp]
      convert err using 1
      field_simp
    _ ≤ (1/(2*(Q : ℝ))) * p := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (rowBound v) (by positivity)
    _ = _ := by ring

/-- Each period coordinate has a certified error from the approximate dual
and place values. The place error is amplified by at most the conductor,
plus the final grid error. -/
theorem tableWriteInterpolant_error (rowBound : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (p : ℝ))
    (places : Fin m ↪ Place F) (Q : ℕ) (hQ : 0 < Q)
    (dual : Matrix (Fin n) (Fin m) ℚ) (y : Fin m → ℚ) (target : Fin m → ℝ)
    {d e U V : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (dualErr : ∀ j w, |(dual j w : ℝ) - places w (θ.traceDual j)| ≤ d)
    (valueErr : ∀ w, |(y w : ℝ) - target w| ≤ e)
    (valueBound : ∀ w, |(y w : ℝ)| ≤ U)
    (dualBound : ∀ j w, |places w (θ.traceDual j)| ≤ V)
    (v : Fin m) :
    |places v (θ.equivFun.symm (writeInterpolant Q dual y)) - target v| ≤
      (p : ℝ) * ((m : ℝ) * (d * U + V * e)) + (p : ℝ) / (2 * Q) := by
  let c := dual *ᵥ y
  let ideal (j : Fin n) := ∑ w, places w (θ.traceDual j) * target w
  let δ := (m : ℝ) * (d * U + V * e)
  have coeff (j : Fin n) : |(c j : ℝ) - ideal j| ≤ δ := by
    simp only [c, ideal, mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, ← Finset.sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    have err (w : Fin m) : |(dual j w : ℝ) * (y w : ℝ) -
        places w (θ.traceDual j) * target w| ≤ d * U + V * e := by
      rw [show (dual j w : ℝ) * (y w : ℝ) - places w (θ.traceDual j) * target w =
        ((dual j w : ℝ) - places w (θ.traceDual j)) * (y w : ℝ) +
          places w (θ.traceDual j) * ((y w : ℝ) - target w) by ring]
      refine (abs_add_le ..).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul (dualErr j w) (valueBound w) (abs_nonneg _) hd
      · rw [abs_mul]
        exact mul_le_mul (dualBound j w) (valueErr w) (abs_nonneg _) hV
    simpa only [δ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (Fin m))) => err w)
  have before : |places v (θ.equivFun.symm c) - target v| ≤ (p : ℝ) * δ := by
    rw [periodEvaluation, ← interpolateReal θ places target v, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |(c j : ℝ) * places v (θ j) - ideal j * places v (θ j)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ j, δ * |places v (θ j)| := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (coeff j) (abs_nonneg _)
      _ ≤ (p : ℝ) * δ := by
        rw [← Finset.mul_sum, mul_comm (p : ℝ)]
        exact mul_le_mul_of_nonneg_left (rowBound (places v)) (by dsimp [δ]; positivity)
  have mesh := tableEntryMeshError rowBound (places v) Q hQ c
  change |places v (θ.equivFun.symm (roundedEntry Q c)) - target v| ≤ _
  rw [show places v (θ.equivFun.symm (roundedEntry Q c)) - target v =
      (places v (θ.equivFun.symm (roundedEntry Q c)) - places v (θ.equivFun.symm c)) +
        (places v (θ.equivFun.symm c) - target v) by ring]
  exact (abs_add_le ..).trans ((add_le_add mesh before).trans_eq (add_comm ..))

theorem tableWriteEmbeddingTrial_error (rowBound : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (p : ℝ))
    (places : Fin m ↪ Place F) (Q : ℕ) (hQ : 0 < Q)
    (dual : Matrix (Fin n) (Fin m) ℚ) (f : Fin L → Fin r → Fin m → ℚ)
    (exactF : Fin m → Fin L → Fin r → ℝ) (bits : Fin s → Fin L → Bool)
    {d e U V : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (dualErr : ∀ j w, |(dual j w : ℝ) - places w (θ.traceDual j)| ≤ d)
    (factorErr : ∀ w l j, |(f l j w : ℝ) - exactF w l j| ≤ e)
    (signedBound : ∀ w i j, |(signedRows f bits i j w : ℝ)| ≤ U)
    (dualBound : ∀ j w, |places w (θ.traceDual j)| ≤ V)
    (w : Fin m) (i : Fin s) (j : Fin r) :
    |readFun θ (places w) (writeEmbeddingTrial Q dual f bits i) j - signedFun (exactF w) (bits i) j| ≤
      (p : ℝ) * ((m : ℝ) * (d * U + V * ((L : ℝ) * e))) + (p : ℝ) / (2 * Q) := by
  exact tableWriteInterpolant_error rowBound places Q hQ dual (signedRows f bits i j)
    (fun v => signedFun (exactF v) (bits i) j) hd (by positivity) hU hV dualErr
    (fun v => signedPlace_error f exactF bits factorErr v i j) (fun v => signedBound v i j) dualBound w

/-- The rounded placewise-sign trial inherits the upstream tail bound with the
explicit mesh and interpolation error on the finite tests. -/
theorem tableWriteEmbeddingTrial_failure (rowBound : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (p : ℝ))
    (places : Fin m ↪ Place F) (Q : ℕ) (hQ : 0 < Q)
    (dual : Matrix (Fin n) (Fin m) ℚ) (f : Fin L → Fin r → Fin m → ℚ)
    (exactF : Fin m → Fin L → Fin r → ℝ)
    {d e U V H loss b ε : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hH : 0 ≤ H) (hLoss : 0 ≤ loss) (hb : 0 < b) (hε : 0 < ε) (hε4 : ε ≤ 4) (hs : 0 < s)
    (dualErr : ∀ j w, |(dual j w : ℝ) - places w (θ.traceDual j)| ≤ d)
    (factorErr : ∀ w l j, |(f l j w : ℝ) - exactF w l j| ≤ e)
    (signedBound : ∀ (bits : Fin s → Fin L → Bool) w i j, |(signedRows f bits i j w : ℝ)| ≤ U)
    (dualBound : ∀ j w, |places w (θ.traceDual j)| ≤ V)
    (B T : Fin m → Matrix (Fin r) (Fin r) ℝ)
    (squares : ∀ w, ∑ l, sqf (exactF w l) = B w)
    (upper : ∀ w, B w ≤ b • T w)
    (Z : Fin m → Finset (Fin r → ℂ)) (pairs : Fin m → Finset ((Fin r → ℂ) × (Fin r → ℂ)))
    (M : ℕ) (num : ∀ w, (Z w).card ≤ M) (num₂ : ∀ w, (pairs w).card ≤ M)
    (unit : ∀ w, ∀ z ∈ Z w, hermitianProduct (T w) z = 1)
    (unit₂ : ∀ w, ∀ z ∈ pairs w, hermitianProduct (T w) z.1 = 1 ∧ hermitianProduct (T w) z.2 = 1)
    (included : ∀ w, ∀ z ∈ pairs w, z.1 ∈ Z w ∧ z.2 ∈ Z w)
    (evalBound : ∀ w, ∀ z ∈ Z w,
      ((p : ℝ) * ((m : ℝ) * (d * U + V * ((L : ℝ) * e))) + (p : ℝ) / (2 * Q)) *
        (∑ j, ‖z j‖) ≤ loss) :
    (PMF.uniformOfFintype (Fin s → Fin L → Bool)).prob {bits |
      ¬ SketchEvent B Z pairs ((H + loss)^2) (√2 * ε * b + loss * (2 * H + loss))
        (fun w i => readFun θ (places w) (writeEmbeddingTrial Q dual f bits i))} ≤
      2 * Fintype.card (Fin m) * M * s * Real.exp (-(H^2) / (4 * b)) +
        4 * Fintype.card (Fin m) * M * Real.exp (-(ε^2 * s) / 32) := by
  have raw := pr_signedFun_bad (u := exactF) hb
    (fun w => (squares w).le.trans (upper w)) hε hε4 hs num num₂ unit unit₂ (H^2)
  simp_rw [squares] at raw
  refine le_trans ?_ raw
  apply PMF.pr_mono
  intro bits bad good
  apply bad
  apply sketchEvent_round hH hLoss included _ good
  intro w i z hz'
  refine le_trans ?_ (evalBound w z hz')
  rw [← Pi.sub_apply, ← map_sub, complexValue_apply, dotProduct, Finset.mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change ‖((readFun θ (places w) (writeEmbeddingTrial Q dual f bits i) j -
    signedFun (exactF w) (bits i) j : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact
    (tableWriteEmbeddingTrial_error rowBound places Q hQ dual f exactF bits hd he hU hV
      dualErr factorErr (signedBound bits) dualBound w i j)

end PrimeFiltration
