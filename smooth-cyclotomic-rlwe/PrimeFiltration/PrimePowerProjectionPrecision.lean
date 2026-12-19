import PrimeFiltration.PrimePowerProjectionInput
import PrimeFiltration.PrimePowerRounding
import PrimeFiltration.TablePrecisionBounds

namespace PrimeFiltration

open QL QL.Descent Module NumberField Matrix Finset OneField TablePrecision

/-- The trial with both arithmetic precisions chosen from its written input. -/
noncomputable def primePowerPrecisionTrial {n r : ℕ} (m q Q s : ℕ) (cells : List (List ℕ))
    (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Σ L : ℕ, (Fin s → Fin L → Bool) → Fin s → Fin r → Fin n → ℚ :=
  let k := factorPrecision q (factorMagnitude m (primePowerInputFactors T B))
  primePowerProjectionTrial m (2*k) k Q s cells T B

theorem primePowerPrecisionTrial_poly {Γ : Ctx} {m n r q Q s : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {cells : Γ.ι → List (List ℕ)}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {bits : ∀ i, Fin (s i) → Fin (primePowerInputFactors (T i) (B i)).length → Bool}
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hr : PolyU Γ r) (hq : PolyU Γ q)
    (hQ : Poly Γ Q) (hs : PolyU Γ s) (hc : Poly Γ cells) (hT : Poly Γ T) (hB : Poly Γ B)
    (hbits : Poly Γ bits) :
    Poly Γ fun i => (primePowerPrecisionTrial (m i) (q i) (Q i) (s i) (cells i) (T i) (B i)).2 (bits i) := by
  have count := factorMagnitude_poly hm.toPoly (PolyEnum.fin hn) (PolyEnum.fin hr) (primePowerInputFactors_poly hn hr hT hB)
  have prec := factorPrecision_poly hq count
  have double : PolyU Γ fun i => 2 * factorPrecision (q i) (factorMagnitude (m i) (primePowerInputFactors (T i) (B i))) :=
    (prec.un_add prec).congr fun _ => by simp only [Nat.two_mul]
  exact primePowerProjectionTrial_poly hm hn hr double prec hQ hs hc hT hB hbits

variable {p a n r : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(a+1)} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod (p^(a+1)))}
    {T : Fin n → Fin n → Fin n → ℚ}

set_option maxHeartbeats 500000 in
/-- A requested dyadic error determines both precisions from the original
written input. The returned real factors have its covariance, and the two
computed tables approximate the dual and factors to the requested error. -/
theorem primePowerProjectionTrial_precision (hz : IsPrimitiveRoot ζ (p^(a+1))) (odd : 2 < p)
    (pres : IsPrimePowerPeriodPresentation ζ F θ A) (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef) :
    let m := p^(a+1)
    let factors := primePowerInputFactors T B
    ∃ places : Fin n ≃ Place F,
      (∀ w, ∑ l : Fin factors.length, sqf (fun j =>
        √(places w (θ.equivFun.symm (factors.get l).1)) *
          places w (θ.equivFun.symm ((factors.get l).2 j))) =
          (B.map θ.equivFun.symm).map (places w)) ∧
      ∀ q : ℕ,
        let k := factorPrecision q (factorMagnitude m factors)
        let vals := primePowerPlaceValues m (2*k) n (writeCells A)
        let approx := primePowerProjectionTables k T vals
          (primePowerPlaceValues m (2*k + primePowerDualExtra m T) n (writeCells A)) factors
        (∀ j w, |(approx.1 j w : ℝ) - places w (θ.traceDual j)| ≤ (2⁻¹ : ℝ)^q) ∧
        (∀ (l : Fin factors.length) j w,
          |(approx.2 l j w : ℝ) - √(places w (θ.equivFun.symm (factors.get l).1)) *
            places w (θ.equivFun.symm ((factors.get l).2 j))| ≤ (2⁻¹ : ℝ)^q) := by
  let m := p^(a+1)
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨places, covariance, dual, factor⟩ := primePowerProjectionTrial_tables hz odd pres hT hOne v₀ B psd
  obtain ⟨labels, eval⟩ := primePowerPlaceValues_error hz pres odd
  let factors := primePowerInputFactors T B
  let C := factorMagnitude m factors
  have C1 : (1 : ℝ) ≤ C := by exact_mod_cast (Nat.le_add_right 1 _)
  have C0 : (0 : ℝ) ≤ C := zero_le_one.trans C1
  have p0 : (0 : ℝ) ≤ m := by positivity
  refine ⟨places, covariance, fun q => ?_⟩
  let k := factorPrecision q C
  let u := (2⁻¹ : ℝ)^k
  have hqk : q ≤ k := by dsimp [k, factorPrecision]; omega
  have u0 : 0 ≤ u := by dsimp [u]; positivity
  have u1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have u2 : u^2 ≤ u := by nlinarith [mul_nonneg u0 (sub_nonneg.mpr u1)]
  have pow2 : (2⁻¹ : ℝ)^(2*k) = u^2 := by rw [Nat.mul_comm, pow_mul]
  constructor
  · intro j w
    exact (dual (2*k) k j w).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : q ≤ 2*k))
  · intro l j w
    let v := places w
    let wgt := (factors.get l).1
    let row := (factors.get l).2 j
    let vals := primePowerPlaceValues m (2*k) n (writeCells A)
    have basisBound (i : Fin n) : |v (θ i)| ≤ (m : ℝ) :=
      (Finset.single_le_sum (fun t _ => abs_nonneg (v (θ t))) (mem_univ i)).trans (primePower_periodRowBound hz pres v)
    have writtenBound (i : Fin n) : |(vals w i : ℝ)| ≤ 2 * m := by
      have clean : |labels w (θ i)| ≤ (m : ℝ) :=
        (Finset.single_le_sum (fun t _ => abs_nonneg (labels w (θ t))) (mem_univ i)).trans
          (primePower_periodRowBound hz pres (labels w))
      have card : ((A i).card : ℝ) ≤ m := by
        exact_mod_cast ((Finset.card_le_univ (A i)).trans_eq (ZMod.card m))
      have err := (eval (2*k) w i).trans (mul_le_mul card
        (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) p0)
      have diff := (abs_sub_abs_le_abs_sub (vals w i : ℝ) (labels w (θ i))).trans err
      linarith
    have bw := (weightedCoefficient_le m factors l).1
    have br := (weightedCoefficient_le m factors l).2 j
    have exactWeight : √(v (θ.equivFun.symm wgt)) ≤ C := by
      apply (Real.sqrt_le_left C0).2
      have mag := (exactPlaceMagnitude θ v m basisBound wgt).trans bw
      have upper := (le_abs_self _).trans mag
      nlinarith [mul_nonneg C0 (sub_nonneg.mpr C1)]
    have approximateRow : |(evaluateAtApproximation (vals w) row : ℝ)| ≤ 2 * (C : ℝ) := by
      simp only [evaluateAtApproximation, dotProduct, Rat.cast_sum, Rat.cast_mul]
      apply (abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ i, (2 * (m : ℝ)) * |(row i : ℝ)| := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, mul_comm (2 * (m : ℝ))]
          exact mul_le_mul_of_nonneg_left (writtenBound i) (abs_nonneg _)
        _ ≤ _ := by rw [← Finset.mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left br (by norm_num)
    have scaleW : (m : ℝ) * (2⁻¹ : ℝ)^(2*k) * ∑ i, |(wgt i : ℝ)| ≤ (C : ℝ) * u^2 := by
      rw [pow2, mul_right_comm]
      exact mul_le_mul_of_nonneg_right bw (sq_nonneg _)
    have scaleR : (m : ℝ) * (2⁻¹ : ℝ)^(2*k) * ∑ i, |(row i : ℝ)| ≤ (C : ℝ) * u := by
      rw [pow2, mul_right_comm]
      exact mul_le_mul br u2 (sq_nonneg _) C0
    have scaleRoot : √((m : ℝ) * (2⁻¹ : ℝ)^(2*k) * ∑ i, |(wgt i : ℝ)|) ≤ (C : ℝ) * u := by
      apply (Real.sqrt_le_left (mul_nonneg C0 u0)).2
      exact scaleW.trans (by rw [mul_pow]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
                             nlinarith [mul_nonneg C0 (sub_nonneg.mpr C1)])
    refine (factor (2*k) k l j w).trans ?_
    calc
      _ ≤ (u + (C : ℝ)*u) * (2*C) + (C : ℝ) * (C*u) := by
        apply add_le_add
        · exact mul_le_mul (add_le_add le_rfl scaleRoot) approximateRow (abs_nonneg _) (by positivity)
        · exact mul_le_mul exactWeight scaleR (by positivity) C0
      _ ≤ 8 * (C : ℝ)^2 * u := by
        have biggest := mul_nonneg (mul_nonneg C0 u0) (sub_nonneg.mpr C1)
        nlinarith
      _ ≤ (2⁻¹ : ℝ)^q := smallDyadic q C (by exact_mod_cast C1)

end PrimeFiltration
