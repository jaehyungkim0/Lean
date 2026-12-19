import PrimeFiltration.SmoothTotientProjection
import PrimeFiltration.TablePrecisionBounds

namespace PrimeFiltration

open QL QL.Descent Module NumberField Matrix Finset OneField TablePrecision

/-- Set both precisions from the requested error and the actual written factors. -/
noncomputable def smoothPrecisionTrial {n r N : ℕ} (m q Q s : ℕ) [NeZero m]
    (C : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :=
  let k := factorPrecision q (factorMagnitude m (smoothFactors T B))
  smoothProjectionTrial m (2*k) k Q s C T B

theorem smoothPrecisionTrial_poly {Γ : Ctx} {m n r N q Q s : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {C : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {bits : ∀ i, Fin (s i) → Fin (smoothFactors (T i) (B i)).length → Bool}
    (hm : PolyU Γ m) (hN : PolyU Γ N) (hn : PolyU Γ n) (hr : PolyU Γ r) (hq : PolyU Γ q)
    (hQ : Poly Γ Q) (hs : PolyU Γ s) (hC : Poly Γ C) (hT : Poly Γ T) (hB : Poly Γ B) (hbits : Poly Γ bits) :
    Poly Γ fun i => (smoothPrecisionTrial (m i) (q i) (Q i) (s i) (C i) (T i) (B i)).2 (bits i) := by
  let k := factorPrecision_poly hq (factorMagnitude_poly hm.toPoly (PolyEnum.fin hn) (PolyEnum.fin hr) (smoothFactors_poly hn hr hT hB))
  exact smoothProjectionTrial_poly hm hN hn hr ((Poly.un_const 2).un_mul k) k hQ hs hC hT hB hbits

set_option maxHeartbeats 1000000 in
theorem smoothProjectionTrial_precision {m n r : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (F : IntermediateField ℚ K) [IsTotallyReal F] (θ : Basis (Fin n) ℚ F)
    (C : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ j, C.col j = (root.powerBasis ℚ).basis.equivFun (θ j : K))
    (short : ∀ (w : Place F) i, |w (θ i)| ≤ m)
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T) (v₀ : Place F)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef) :
    let fs := smoothFactors T B
    ∃ places : Fin n ≃ Place F, (∀ w, (∑ l : Fin fs.length, sqf (fun j =>
      √(places w (θ.equivFun.symm (fs.get l).1)) * places w (θ.equivFun.symm ((fs.get l).2 j)))) =
        (B.map θ.equivFun.symm).map (places w)) ∧ ∀ q : ℕ,
      let k := factorPrecision q (factorMagnitude m fs)
      let vals := smoothPlaceValues (m := m) (2*k) C
      (∀ j w, |(smoothDualValues (m := m) (2*k) C T j w : ℝ) - places w (θ.traceDual j)| ≤ (2⁻¹ : ℝ)^q) ∧
      ∀ (l : Fin fs.length) j w, |(smoothProjectionFactors k vals fs l j w : ℝ) -
        √(places w (θ.equivFun.symm (fs.get l).1)) * places w (θ.equivFun.symm ((fs.get l).2 j))| ≤ (2⁻¹ : ℝ)^q := by
  intro fs
  obtain ⟨places,approx,dual⟩ := smoothDualValues_error root F θ C cols hT
  obtain ⟨cov,pos⟩ := smoothProjection_covariance hT v₀ B psd
  refine ⟨places,fun w => cov (places w),fun q => ?_⟩
  let H := factorMagnitude m fs
  let k := factorPrecision q H
  let u := (2⁻¹ : ℝ)^k
  have H1 : (1 : ℝ) ≤ H := by exact_mod_cast (Nat.le_add_right 1 _)
  have H0 := zero_le_one.trans H1
  have u0 : 0 ≤ u := by positivity
  have u1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have u2 : u^2 ≤ u := by nlinarith [mul_nonneg u0 (sub_nonneg.mpr u1)]
  have pow2 : (2⁻¹ : ℝ)^(2*k) = u^2 := by rw [Nat.mul_comm,pow_mul]
  have qk : q ≤ k := by dsimp [k,factorPrecision]; omega
  refine ⟨fun j w => (dual _ j w).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : q ≤ 2*k)),?_⟩
  intro l j w
  let v := places w
  let vals := smoothPlaceValues (m := m) (2*k) C
  let wt := (fs.get l).1
  let row := (fs.get l).2 j
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have er (i) : |(vals w i : ℝ)-v (θ i)| ≤ (m:ℝ)*(2⁻¹ : ℝ)^(2*k) :=
    (approx _ w i).trans (le_mul_of_one_le_left (by positivity) hm)
  have vb (i) : |(vals w i : ℝ)| ≤ 2*m := by
    have h := (abs_sub_abs_le_abs_sub (vals w i : ℝ) (v (θ i))).trans (approx (2*k) w i)
    have p : (2⁻¹ : ℝ)^(2*k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [short v i]
  have bw := (weightedCoefficient_le m fs l).1
  have br := (weightedCoefficient_le m fs l).2 j
  have weight : √(v (θ.equivFun.symm wt)) ≤ H := by
    apply (Real.sqrt_le_left H0).2
    have a := (le_abs_self _).trans ((exactPlaceMagnitude θ v m (short v) wt).trans bw)
    nlinarith [mul_nonneg H0 (sub_nonneg.mpr H1)]
  have coeff : |(evaluateAtApproximation (vals w) row : ℝ)| ≤ 2*(H:ℝ) := by
    simp only [evaluateAtApproximation,dotProduct,Rat.cast_sum,Rat.cast_mul]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ i, (2*(m:ℝ))*|(row i : ℝ)| := Finset.sum_le_sum fun i _ => by
        rw [abs_mul,mul_comm (2*(m:ℝ))]
        exact mul_le_mul_of_nonneg_left (vb i) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.mul_sum,mul_assoc]; exact mul_le_mul_of_nonneg_left br (by norm_num)
  let δ := (m : ℝ)*(2⁻¹ : ℝ)^(2*k)
  have ew : δ * ∑ i, |(wt i : ℝ)| ≤ ((H:ℝ)*u)^2 := by
    dsimp only [δ]
    rw [pow2,mul_right_comm,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact bw.trans (by nlinarith [mul_nonneg H0 (sub_nonneg.mpr H1)])
  have ec : δ * ∑ i, |(row i : ℝ)| ≤ (H:ℝ)*u := by
    dsimp only [δ]
    rw [pow2,mul_right_comm]
    exact mul_le_mul br u2 (sq_nonneg _) H0
  apply (preparePlaceFactor_error θ v k (vals w) wt row er (pos l v).le (mul_nonneg H0 u0) ew ec coeff).trans
  calc
    _ ≤ (u+(H:ℝ)*u)*(2*H) + (H:ℝ)*(H*u) := by gcongr
    _ ≤ 8*(H:ℝ)^2*u := by nlinarith [mul_nonneg (mul_nonneg H0 u0) (sub_nonneg.mpr H1)]
    _ ≤ _ := smallDyadic q H (by exact_mod_cast H1)

end PrimeFiltration
