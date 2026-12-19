import PrimeFiltration.SmoothTotientSketchBounds
import PrimeFiltration.TableEmbeddingTrial
import PrimeFiltration.PeriodSketchHalf

namespace PrimeFiltration

open QL QL.Descent Module NumberField Matrix Finset ProbabilityTheory Real OneField
open scoped MatrixOrder

set_option maxHeartbeats 1800000 in
/-- Finite-net failure and integer output bounds for the signed trial on any totally real cyclotomic subfield. -/
theorem smoothPrecisionTrial_failure {m n r s : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (F : IntermediateField ℚ K) [IsTotallyReal F] (basis : Basis (Fin n) ℤ (𝓞 F))
    (C : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ j, C.col j = (root.powerBasis ℚ).basis.equivFun ((basis j : F) : K))
    (short : ∀ (w : Place F) j, |w (basis j : F)| ≤ m)
    (table : Fin n → Fin n → Fin n → ℚ)
    (hT : IsMultiplicationTable (basis.localizationLocalization ℚ (nonZeroDivisors ℤ) F) table)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    let θ := basis.localizationLocalization ℚ (nonZeroDivisors ℤ) F
    let height := ((n:ℝ)*m)^n
    ∀ (_psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef)
    (q Q : ℕ) (_hQ : 0 < Q) (_hs : 0 < s)
    (T : Place F → Matrix (Fin r) (Fin r) ℝ) {G H loss b ε : ℝ}
    (_hG : 0 ≤ G) (_hH : 0 ≤ H) (_hLoss : 0 ≤ loss)
    (_hb : 0 < b) (_hε : 0 < ε) (_hε4 : ε ≤ 4)
    (_upper : ∀ v : Place F, ((B.map θ.equivFun.symm).map v) ≤ b • T v)
    (_diag : ∀ v j, b * T v j j ≤ G)
    (Z : Place F → Finset (Fin r → ℂ)) (pairs : Place F → Finset ((Fin r → ℂ) × (Fin r → ℂ)))
    (M : ℕ) (_num : ∀ v, (Z v).card ≤ M) (_num₂ : ∀ v, (pairs v).card ≤ M)
    (_unit : ∀ v, ∀ z ∈ Z v, hermitianProduct (T v) z = 1)
    (_unit₂ : ∀ v, ∀ z ∈ pairs v, hermitianProduct (T v) z.1 = 1 ∧ hermitianProduct (T v) z.2 = 1)
    (_included : ∀ v, ∀ z ∈ pairs v, z.1 ∈ Z v ∧ z.2 ∈ Z v)
    (_evalBound : ∀ v, ∀ z ∈ Z v,
      (((n*m : ℕ) : ℝ) * ((n : ℝ) * ((2⁻¹ : ℝ)^q * (√((r : ℝ)*G) + r) +
        height * ((r : ℝ) * (2⁻¹ : ℝ)^q))) + ((n*m : ℕ) : ℝ) / (2 * Q)) * (∑ j, ‖z j‖) ≤ loss),
    let trial := smoothPrecisionTrial m q Q s C table B
    ∃ places : Fin n ≃ Place F,
      (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob {bits |
        ¬ SketchEvent (fun w => ((B.map θ.equivFun.symm).map (places w))) (Z ∘ places) (pairs ∘ places)
          ((H + loss)^2) (√2 * ε * b + loss * (2 * H + loss))
          (fun w i => readFun θ (places w) (trial.2 bits i))} ≤
        2 * Fintype.card (Fin n) * M * s * Real.exp (-(H^2) / (4 * b)) +
          4 * Fintype.card (Fin n) * M * Real.exp (-(ε^2 * s) / 32) ∧
      ∀ bits i j a, ∃ z : ℤ, trial.2 bits i j a = z / (Q : ℚ) ∧
        |(z : ℝ)| ≤ Q * ((n : ℝ) * ((height+1) * (√((r : ℝ)*G) + r))) + 1/2 := by
  intro θ height psd q Q hQ hs T G H loss b ε hG hH hLoss hb hε hε4 upper diag Z pairs M num num₂ unit unit₂ included evalBound
  let factors := smoothFactors table B
  let L := factors.length
  let k := factorPrecision q (factorMagnitude m factors)
  let tables := (smoothDualValues (m := m) (2*k) C table, smoothProjectionFactors k (smoothPlaceValues (m := m) (2*k) C) factors)
  let e := (2⁻¹ : ℝ)^q
  let U := √((r : ℝ)*G) + r
  have e0 : 0 ≤ e := by dsimp [e]; positivity
  have e1 : e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have U0 : 0 ≤ U := by dsimp [U]; positivity
  have width : (L : ℝ) ≤ r := by
    exact_mod_cast (smoothFactors_width table B)
  have basisEq (j) : θ j = (basis j : F) := Basis.localizationLocalization_apply ..
  obtain ⟨places, covariance, error⟩ := smoothProjectionTrial_precision root F θ C
    (fun j => basisEq j ▸ cols j) (fun w j => basisEq j ▸ short w j) hT v₀ B psd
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
  have trueDual (j w : Fin n) : |places w (θ.traceDual j)| ≤ height :=
    smoothTraceDual_place_bound basis places (by exact_mod_cast NeZero.pos m) short j w
  have height0 : 0 ≤ height := by positivity
  have tableDual (j w : Fin n) : |(tables.1 j w : ℝ)| ≤ height+1 := by
    have diff := (abs_sub_abs_le_abs_sub (tables.1 j w : ℝ) (places w (θ.traceDual j))).trans (dual j w)
    change |(tables.1 j w : ℝ)| - |places w (θ.traceDual j)| ≤ e at diff
    linarith only [diff,trueDual j w,e1]
  have rowsum (v : Place F) : ∑ j, |v (θ j)| ≤ ((n*m : ℕ) : ℝ) :=
    (Finset.sum_le_sum (fun j _ => basisEq j ▸ short v j)).trans_eq (by simp)
  refine ⟨places, ?_, ?_⟩
  · apply tableWriteEmbeddingTrial_failure rowsum places.toEmbedding Q hQ tables.1 tables.2 exactF
      e0 e0 U0 height0 hH hLoss hb hε hε4 hs dual (fun w l j => factor l j w)
      signed trueDual (fun w => ((B.map θ.equivFun.symm).map (places w))) (T ∘ places) covariance
      (fun w => upper (places w)) (Z ∘ places) (pairs ∘ places) M (fun w => num (places w))
      (fun w => num₂ (places w)) (fun w => unit (places w)) (fun w => unit₂ (places w))
      (fun w => included (places w))
    intro w z hz
    refine (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).trans
      (evalBound (places w) z hz)
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (n*m))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    refine add_le_add le_rfl ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right width e0) height0
  · intro bits i j a
    let signedValues := signedRows tables.2 bits i j
    let z := gridNumerator Q ((tables.1 *ᵥ signedValues) a)
    exact ⟨z, rfl, interpolant_numerator_bound Q tables.1 signedValues (by positivity)
      tableDual (fun w => signed bits w i j) a⟩

end PrimeFiltration
