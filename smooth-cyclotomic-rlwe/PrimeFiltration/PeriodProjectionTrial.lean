import PrimeFiltration.PeriodProjectionPrecision

namespace PrimeFiltration.OneField
open QL QL.Descent Module NumberField Matrix Finset ProbabilityTheory
open scoped MatrixOrder

variable {p n r s : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

private theorem periodDual_bound (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (v : Place F) (j : Fin n) :
    |v (θ.traceDual j)| ≤ 2 := by
  have basisBound : |v (θ j)| ≤ (p : ℝ) :=
    (Finset.single_le_sum (fun i _ => abs_nonneg (v (θ i))) (mem_univ j)).trans (periodRowBound hz pres v)
  have err := approximateDual_error hz pres size v j 0 (by simpa using basisBound)
  have pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have card : ((A j).card : ℝ) ≤ p := by
    exact_mod_cast ((Finset.card_le_univ (A j)).trans_eq (ZMod.card p))
  have small : |(approximateDual p (A j).card 0 : ℝ)| ≤ 1 := by
    simp only [approximateDual, zero_sub, Rat.cast_div, Rat.cast_neg, Rat.cast_natCast,
      abs_div, abs_neg]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ ((A j).card : ℝ) from Nat.cast_nonneg _),
      abs_of_pos pos]
    exact (div_le_iff₀ pos).2 (by simpa only [one_mul] using card)
  rw [div_self pos.ne'] at err
  have diff := (abs_sub_abs_le_abs_sub (v (θ.traceDual j)) (approximateDual p (A j).card 0 : ℝ)).trans
    ((abs_sub_comm ..).le.trans err)
  linarith

/-- A trial started from the written matrix has the rounded finite-net tail
bound. Its result lies on the requested grid, with numerator magnitude
controlled by the comparison metric, rank and grid denominator. -/
theorem precisionPeriodTrial_failure (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ j, (A j).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef)
    (q Q : ℕ) (hQ : 0 < Q) (hs : 0 < s)
    (T : Place F → Matrix (Fin r) (Fin r) ℝ) {G H loss b ε : ℝ}
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hLoss : 0 ≤ loss)
    (hb : 0 < b) (hε : 0 < ε) (hε4 : ε ≤ 4)
    (upper : ∀ v : Place F, ((B.map θ.equivFun.symm).map v) ≤ b • T v)
    (diag : ∀ v j, b * T v j j ≤ G)
    (Z : Place F → Finset (Fin r → ℂ)) (pairs : Place F → Finset ((Fin r → ℂ) × (Fin r → ℂ)))
    (M : ℕ) (num : ∀ v, (Z v).card ≤ M) (num₂ : ∀ v, (pairs v).card ≤ M)
    (unit : ∀ v, ∀ z ∈ Z v, hermitianProduct (T v) z = 1)
    (unit₂ : ∀ v, ∀ z ∈ pairs v, hermitianProduct (T v) z.1 = 1 ∧ hermitianProduct (T v) z.2 = 1)
    (included : ∀ v, ∀ z ∈ pairs v, z.1 ∈ Z v ∧ z.2 ∈ Z v)
    (evalBound : ∀ v, ∀ z ∈ Z v,
      ((p : ℝ) * ((n : ℝ) * ((2⁻¹ : ℝ)^q * (√((r : ℝ)*G) + r) +
        2 * ((r : ℝ) * (2⁻¹ : ℝ)^q))) + (p : ℝ) / (2 * Q)) * (∑ j, ‖z j‖) ≤ loss) :
    let trial := precisionPeriodTrial p q Q s (writeCells A) B
    ∃ places : Fin n ≃ Place F,
      (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob {bits |
        ¬ SketchEvent (fun w => ((B.map θ.equivFun.symm).map (places w))) (Z ∘ places) (pairs ∘ places)
          ((H + loss)^2) (√2 * ε * b + loss * (2 * H + loss))
          (fun w i => readFun θ (places w) (trial.2 bits i))} ≤
        2 * Fintype.card (Fin n) * M * s * Real.exp (-(H^2) / (4 * b)) +
          4 * Fintype.card (Fin n) * M * Real.exp (-(ε^2 * s) / 32) ∧
      ∀ bits i j a, ∃ z : ℤ, trial.2 bits i j a = z / (Q : ℚ) ∧
        |(z : ℝ)| ≤ Q * ((n : ℝ) * (3 * (√((r : ℝ)*G) + r))) + 1/2 := by
  let factors := inputFactors p (writeCells A) B
  let L := factors.length
  let k := factorPrecision q (factorMagnitude p factors)
  let tables := projectionTables p k (writeCells A) (writePeriodValues p (2*k) n (writeCells A)) factors
  let e := (2⁻¹ : ℝ)^q
  let U := √((r : ℝ)*G) + r
  have e0 : 0 ≤ e := by dsimp [e]; positivity
  have e1 : e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have U0 : 0 ≤ U := by dsimp [U]; positivity
  have width : (L : ℝ) ≤ r := by
    exact_mod_cast (writtenPeriodTrial_width p (2*k) k Q s (writeCells A) B)
  obtain ⟨places, covariance, error⟩ := writtenPeriodTrial_precision hz pres size realField v₀ B psd
  obtain ⟨dual, factor⟩ := error q
  let exactF (w : Fin n) (l : Fin L) (j : Fin r) :=
    √(places w (θ.equivFun.symm (factors.get l).1)) *
      places w (θ.equivFun.symm ((factors.get l).2 j))
  have rawUpper (w : Fin n) : (∑ l, sqf (exactF w l)) ≤ b • T (places w) :=
    (covariance w).le.trans (upper (places w))
  have signed (bits : Fin s → Fin L → Bool) (w : Fin n) (i : Fin s) (j : Fin r) :
      |(signedRows tables.2 bits i j w : ℝ)| ≤ U := by
    have localBound := signedRows_magnitude tables.2 exactF bits (T ∘ places) rawUpper
      (fun w l j => factor l j w) w i j
    refine localBound.trans (add_le_add (Real.sqrt_le_sqrt ?_) ?_)
    · exact (mul_le_mul_of_nonneg_left (diag (places w) j) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right width hG)
    · change (L : ℝ) * e ≤ (r : ℝ)
      exact (mul_le_mul width e1 e0 (Nat.cast_nonneg r)).trans_eq (mul_one _)
  have trueDual (j w : Fin n) : |places w (θ.traceDual j)| ≤ 2 :=
    periodDual_bound hz pres size (places w) j
  have tableDual (j w : Fin n) : |(tables.1 j w : ℝ)| ≤ 3 := by
    have diff := (abs_sub_abs_le_abs_sub (tables.1 j w : ℝ) (places w (θ.traceDual j))).trans
      (dual j w)
    change |(tables.1 j w : ℝ)| - |places w (θ.traceDual j)| ≤ e at diff
    linarith only [diff, trueDual j w, e1]
  refine ⟨places, ?_, ?_⟩
  · apply writeEmbeddingTrial_failure hz pres places.toEmbedding Q hQ tables.1 tables.2 exactF
      e0 e0 U0 (by norm_num) hH hLoss hb hε hε4 hs dual (fun w l j => factor l j w)
      signed trueDual (fun w => ((B.map θ.equivFun.symm).map (places w))) (T ∘ places) covariance
      (fun w => upper (places w)) (Z ∘ places) (pairs ∘ places) M (fun w => num (places w))
      (fun w => num₂ (places w)) (fun w => unit (places w)) (fun w => unit₂ (places w))
      (fun w => included (places w))
    intro w z hz
    refine (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).trans
      (evalBound (places w) z hz)
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    refine add_le_add le_rfl ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right width e0) (by norm_num)
  · intro bits i j a
    let signedValues := signedRows tables.2 bits i j
    let z := gridNumerator Q ((tables.1 *ᵥ signedValues) a)
    exact ⟨z, rfl, interpolant_numerator_bound Q tables.1 signedValues (by norm_num)
      tableDual (fun w => signed bits w i j) a⟩

end PrimeFiltration.OneField
