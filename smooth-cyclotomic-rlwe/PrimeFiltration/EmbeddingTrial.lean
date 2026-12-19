import PrimeFiltration.EmbeddingInterpolation
import PrimeFiltration.EmbeddingSqrt
import PrimeFiltration.RoundedTrial

namespace PrimeFiltration.OneField
open QL QL.Descent Module Matrix Finset ProbabilityTheory
open scoped MatrixOrder

/-- Sign the approximated factors with the same bits at every place, then
interpolate and round each coefficient of the resulting functional. -/
def writeEmbeddingTrial {n m r L s : ℕ} (Q : ℕ) (dual : Matrix (Fin n) (Fin m) ℚ)
    (f : Fin L → Fin r → Fin m → ℚ) (bits : Fin s → Fin L → Bool) :
    Fin s → Fin r → Fin n → ℚ :=
  fun i j => writeInterpolant Q dual (signedRows f bits i j)

private theorem signedRows_poly {Γ : Ctx} {m r L s : Γ.ι → ℕ}
    {f : ∀ i, Fin (L i) → Fin (r i) → Fin (m i) → ℚ}
    {bits : ∀ i, Fin (s i) → Fin (L i) → Bool}
    (hm : PolyEnum Γ fun i => Fin (m i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hL : PolyEnum Γ fun i => Fin (L i)) (hs : PolyEnum Γ fun i => Fin (s i))
    (hf : Poly Γ f) (hbits : Poly Γ bits) :
    Poly Γ fun i => signedRows (f i) (bits i) := by
  apply Poly.lam hs
  apply Poly.lam hr.weaken
  apply Poly.lam hm.weaken.weaken
  simp only [signedRows]
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ hL.weaken.weaken.weaken)
  poly

/-- Polynomial bit cost for the signed sums and rounded interpolation, from
the written approximation tables and bits. All dimensions may vary. -/
theorem writeEmbeddingTrial_poly {Γ : Ctx} {n m r L s Q : Γ.ι → ℕ}
    {dual : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℚ}
    {f : ∀ i, Fin (L i) → Fin (r i) → Fin (m i) → ℚ}
    {bits : ∀ i, Fin (s i) → Fin (L i) → Bool}
    (hm : PolyEnum Γ fun i => Fin (m i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hL : PolyEnum Γ fun i => Fin (L i)) (hs : PolyEnum Γ fun i => Fin (s i))
    (hQ : Poly Γ Q) (hdual : Poly Γ dual) (hf : Poly Γ f) (hbits : Poly Γ bits) :
    Poly Γ fun i => writeEmbeddingTrial (Q i) (dual i) (f i) (bits i) := by
  have sums := signedRows_poly hm hr hL hs hf hbits
  apply Poly.lam hs
  apply Poly.lam hr.weaken
  apply writeInterpolant_poly hQ.weaken.weaken hdual.weaken.weaken
  poly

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

/-- The signed approximation at a basis vector has a magnitude bound from
the comparison metric alone, plus the input factor approximation error. -/
theorem signedRows_magnitude {m r L s : ℕ} (f : Fin L → Fin r → Fin m → ℚ)
    (exactF : Fin m → Fin L → Fin r → ℝ) (bits : Fin s → Fin L → Bool)
    (T : Fin m → Matrix (Fin r) (Fin r) ℝ) {b e : ℝ}
    (upper : ∀ w, ∑ l, sqf (exactF w l) ≤ b • T w)
    (err : ∀ w l j, |(f l j w : ℝ) - exactF w l j| ≤ e)
    (w : Fin m) (i : Fin s) (j : Fin r) :
    |(signedRows f bits i j w : ℝ)| ≤ √((L : ℝ) * (b * T w j j)) + (L : ℝ) * e := by
  let z : Fin r → ℂ := Pi.single j 1
  have raw := normSq_signedFun_le (upper w) z (bits i)
  have starZ : castVec (starRingEnd ℂ) z = z := by
    ext a
    by_cases eq : a = j <;> simp [z, castVec, eq]
  have hT : hermitianProduct (T w) z = T w j j := by
    simp [hermitianProduct_apply, sesq_apply, starZ, z, single_dotProduct]
  have val : ‖complexValue (signedFun (exactF w) (bits i)) z‖ =
      |signedFun (exactF w) (bits i) j| := by
    simp [z, complexValue_apply, Complex.norm_real, Real.norm_eq_abs, castVec]
  rw [val, hT, Fintype.card_fin] at raw
  have exactBound := le_of_sq_le_sq
    (raw.trans_eq (Real.sq_sqrt ((sq_nonneg _).trans raw)).symm) (Real.sqrt_nonneg _)
  have triangle := abs_sub_le (signedRows f bits i j w : ℝ) (signedFun (exactF w) (bits i) j) 0
  exact (show |(signedRows f bits i j w : ℝ)| ≤ _ by
    simpa only [sub_zero, add_comm] using triangle).trans
    (add_le_add exactBound (signedPlace_error f exactF bits err w i j))

variable {p n m r L s : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem writeEmbeddingTrial_error (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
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
  exact writeInterpolant_error hz pres places Q hQ dual (signedRows f bits i j)
    (fun v => signedFun (exactF v) (bits i) j) hd (by positivity) hU hV dualErr
    (fun v => signedPlace_error f exactF bits factorErr v i j) (fun v => signedBound v i j) dualBound w

/-- The rounded placewise-sign trial inherits the upstream tail bound with the
explicit mesh and interpolation error on the finite tests. -/
theorem writeEmbeddingTrial_failure (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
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
    (writeEmbeddingTrial_error hz pres places Q hQ dual f exactF bits hd he hU hV
      dualErr factorErr (signedBound bits) dualBound w i j)

end PrimeFiltration.OneField
