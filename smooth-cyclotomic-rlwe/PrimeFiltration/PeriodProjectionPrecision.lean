import PrimeFiltration.PeriodProjectionInput
import QL.Data.Number.Binary

namespace PrimeFiltration.OneField
open QL QL.Descent Module NumberField Matrix Finset

private def coefficientMagnitude {n : ℕ} (a : Fin n → ℚ) : ℕ :=
  ∑ j, (a j).num.natAbs

/-- A common bound on evaluated weights and row coefficients. Its binary
length is polynomial in the written factors and conductor. -/
def factorMagnitude {n r : ℕ} (p : ℕ) (factors : List (PeriodFactor n r)) : ℕ :=
  1 + p * ∑ l : Fin factors.length,
    (coefficientMagnitude (factors.get l).1 + ∑ j, coefficientMagnitude ((factors.get l).2 j))

private theorem coefficientMagnitude_poly {Γ : Ctx} {n : Γ.ι → ℕ} {a : ∀ i, Fin (n i) → ℚ}
    (hn : PolyEnum Γ fun i => Fin (n i)) (ha : Poly Γ a) :
    Poly Γ fun i => coefficientMagnitude (a i) := by
  exact (Poly.finset_univ hn).finset_sum_nat ((ha.weaken.app Poly.var).rat_num.int_natAbs)

theorem factorMagnitude_poly {Γ : Ctx} {n r p : Γ.ι → ℕ}
    {factors : ∀ i, List (PeriodFactor (n i) (r i))} (hp : Poly Γ p)
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hf : Poly Γ factors) : Poly Γ fun i => factorMagnitude (p i) (factors i) := by
  let Δ := Γ.ext (fun i => Fin (factors i).length) fun _ l => l ∈ Finset.univ
  have term : Poly Δ fun u => (factors u.1).get u.2.1 :=
    hf.weaken.list_get_apply Poly.var
  have rows : Poly Δ fun u => ∑ j, coefficientMagnitude ((factors u.1).get u.2.1 |>.2 j) :=
    (Poly.finset_univ hr.weaken).finset_sum_nat
      (coefficientMagnitude_poly hn.weaken.weaken (term.snd.weaken.app Poly.var))
  exact (Poly.const 1).nat_add (hp.nat_mul ((Poly.finset_univ (PolyEnum.fin hf.un_length)).finset_sum_nat
    ((coefficientMagnitude_poly hn.weaken term.fst).nat_add rows)))

/-- Request factor error at most (2^{-q}), using the logarithm of the
size computed from the written factors. Period evaluation uses twice this
precision so it also controls the square root at zero. -/
def factorPrecision (q C : ℕ) : ℕ := q + (8 * C^2).log2 + 1

theorem factorPrecision_poly {Γ : Ctx} {q C : Γ.ι → ℕ} (hq : PolyU Γ q) (hC : Poly Γ C) :
    PolyU Γ fun i => factorPrecision (q i) (C i) := by
  refine ((hq.un_add (((Poly.const 8).nat_mul (hC.nat_mul hC))).un_log2).un_add (Poly.un_const 1)).congr ?_
  intro i
  simp only [factorPrecision, pow_two]

/-- The trial with both arithmetic precisions chosen from its written input. -/
noncomputable def precisionPeriodTrial {n r : ℕ} (p q Q s : ℕ) (cells : List (List ℕ))
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Σ L : ℕ, (Fin s → Fin L → Bool) → Fin s → Fin r → Fin n → ℚ :=
  let k := factorPrecision q (factorMagnitude p (inputFactors p cells B))
  writtenPeriodTrial p (2*k) k Q s cells B

theorem precisionPeriodTrial_poly {Γ : Ctx} {p n r q Q s : Γ.ι → ℕ}
    {cells : Γ.ι → List (List ℕ)}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {bits : ∀ i, Fin (s i) → Fin (inputFactors (p i) (cells i) (B i)).length → Bool}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hr : PolyU Γ r) (hq : PolyU Γ q)
    (hQ : Poly Γ Q) (hs : PolyU Γ s) (hc : Poly Γ cells) (hB : Poly Γ B)
    (hbits : Poly Γ bits) :
    Poly Γ fun i => (precisionPeriodTrial (p i) (q i) (Q i) (s i) (cells i) (B i)).2 (bits i) := by
  have count := factorMagnitude_poly hp (PolyEnum.fin hn) (PolyEnum.fin hr) (inputFactors_poly hp hn hr hc hB)
  have prec := factorPrecision_poly hq count
  have double : PolyU Γ fun i => 2 * factorPrecision (q i) (factorMagnitude (p i) (inputFactors (p i) (cells i) (B i))) :=
    (prec.un_add prec).congr fun _ => by simp only [Nat.two_mul]
  exact writtenPeriodTrial_poly hp hn hr double prec hQ hs hc hB hbits

private theorem coefficientMagnitude_bound {n : ℕ} (a : Fin n → ℚ) :
    (∑ j, |(a j : ℝ)|) ≤ coefficientMagnitude a := by
  simp only [coefficientMagnitude, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  let x := a j
  change |(x : ℝ)| ≤ (x.num.natAbs : ℝ)
  conv_lhs => rw [← x.num_div_den]
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ (x.den : ℝ) from Nat.cast_nonneg _), ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact div_le_self (by positivity) (by exact_mod_cast x.den_pos)

private theorem exactPlaceMagnitude {E : Type} [Field E] [Algebra ℚ E] {n : ℕ}
    (θ : Basis (Fin n) ℚ E) (v : Place E) (p : ℕ)
    (bounded : ∀ j, |v (θ j)| ≤ (p : ℝ)) (a : Fin n → ℚ) :
    |v (θ.equivFun.symm a)| ≤ (p : ℝ) * ∑ j, |(a j : ℝ)| := by
  have eq : v (θ.equivFun.symm a) = ∑ j, (a j : ℝ) * v (θ j) := by
    simp [Basis.equivFun_symm_apply, Algebra.smul_def]
  rw [eq, Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_comm (p : ℝ)]
  exact mul_le_mul_of_nonneg_left (bounded j) (abs_nonneg _)

private theorem weightedCoefficient_le {n r : ℕ} (p : ℕ) (factors : List (PeriodFactor n r))
    (l : Fin factors.length) :
    ((p : ℝ) * ∑ i, |((factors.get l).1 i : ℝ)| ≤ factorMagnitude p factors) ∧
    ∀ j, (p : ℝ) * ∑ i, |((factors.get l).2 j i : ℝ)| ≤ factorMagnitude p factors := by
  let term (l : Fin factors.length) :=
    coefficientMagnitude (factors.get l).1 + ∑ j, coefficientMagnitude ((factors.get l).2 j)
  have entry : term l ≤ ∑ x, term x := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l)
  have bound (a : Fin n → ℚ) (ha : coefficientMagnitude a ≤ term l) :
      (p : ℝ) * ∑ i, |(a i : ℝ)| ≤ factorMagnitude p factors := by
    have natBound : p * coefficientMagnitude a ≤ factorMagnitude p factors :=
      (Nat.mul_le_mul_left p (ha.trans entry)).trans (Nat.le_add_left _ _)
    exact (mul_le_mul_of_nonneg_left (coefficientMagnitude_bound a) (by positivity)).trans
      (by exact_mod_cast natBound)
  refine ⟨bound _ (Nat.le_add_right _ _), fun j => bound _ ?_⟩
  have row : coefficientMagnitude ((factors.get l).2 j) ≤
      ∑ k, coefficientMagnitude ((factors.get l).2 k) :=
    Finset.single_le_sum (f := fun k => coefficientMagnitude ((factors.get l).2 k))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
  exact row.trans (Nat.le_add_left _ _)

private theorem smallDyadic (q C : ℕ) (hC : 1 ≤ C) :
    (8 : ℝ) * (C : ℝ)^2 * (2⁻¹ : ℝ)^(factorPrecision q C) ≤ (2⁻¹ : ℝ)^q := by
  have pos : 8 * C^2 ≠ 0 := by positivity
  have natBound : 8 * C^2 ≤ 2^((8 * C^2).log2 + 1) :=
    ((Nat.log2_lt pos).1 (Nat.lt_succ_self _)).le
  have bound : (8 : ℝ) * (C : ℝ)^2 ≤ 2^((8 * C^2).log2 + 1) := by exact_mod_cast natBound
  rw [factorPrecision, Nat.add_assoc, pow_add, ← mul_assoc, mul_comm ((8 : ℝ) * (C : ℝ)^2)]
  rw [mul_assoc]
  have cancel : (8 : ℝ) * (C : ℝ)^2 * (2⁻¹ : ℝ)^((8 * C^2).log2 + 1) ≤ 1 := by
    rw [inv_pow, mul_inv_le_iff₀ (by positivity), one_mul]
    exact bound
  exact (mul_le_mul_of_nonneg_left cancel (by positivity)).trans_eq (mul_one _)

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 500000 in
/-- A requested dyadic error determines both precisions from the original
written input. The returned real factors have its covariance, and the two
computed tables approximate the dual and factors to the requested error. -/
theorem writtenPeriodTrial_precision (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef) :
    let factors := inputFactors p (writeCells A) B
    ∃ places : Fin n ≃ Place F,
      (∀ w, ∑ l : Fin factors.length, sqf (fun j =>
        √(places w (θ.equivFun.symm (factors.get l).1)) *
          places w (θ.equivFun.symm ((factors.get l).2 j))) =
          (B.map θ.equivFun.symm).map (places w)) ∧
      ∀ q : ℕ,
        let k := factorPrecision q (factorMagnitude p factors)
        let vals := writePeriodValues p (2*k) n (writeCells A)
        let approx := projectionTables p k (writeCells A) vals factors
        (∀ j w, |(approx.1 j w : ℝ) - places w (θ.traceDual j)| ≤ (2⁻¹ : ℝ)^q) ∧
        (∀ (l : Fin factors.length) j w,
          |(approx.2 l j w : ℝ) - √(places w (θ.equivFun.symm (factors.get l).1)) *
            places w (θ.equivFun.symm ((factors.get l).2 j))| ≤ (2⁻¹ : ℝ)^q) := by
  obtain ⟨places, covariance, dual, factor⟩ := writtenPeriodTrial_tables hz pres size realField v₀ B psd
  obtain ⟨labels, eval⟩ := writePeriodValues_error hz pres realField
  let factors := inputFactors p (writeCells A) B
  let C := factorMagnitude p factors
  have C1 : (1 : ℝ) ≤ C := by exact_mod_cast (Nat.le_add_right 1 _)
  have C0 : (0 : ℝ) ≤ C := zero_le_one.trans C1
  have p0 : (0 : ℝ) ≤ p := by positivity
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
    let vals := writePeriodValues p (2*k) n (writeCells A)
    have basisBound (i : Fin n) : |v (θ i)| ≤ (p : ℝ) :=
      (Finset.single_le_sum (fun t _ => abs_nonneg (v (θ t))) (mem_univ i)).trans (periodRowBound hz pres v)
    have writtenBound (i : Fin n) : |(vals w i : ℝ)| ≤ 2 * p := by
      have clean : |labels w (θ i)| ≤ (p : ℝ) :=
        (Finset.single_le_sum (fun t _ => abs_nonneg (labels w (θ t))) (mem_univ i)).trans
          (periodRowBound hz pres (labels w))
      have card : ((A i).card : ℝ) ≤ p := by
        exact_mod_cast ((Finset.card_le_univ (A i)).trans_eq (ZMod.card p))
      have err := (eval (2*k) w i).trans (mul_le_mul card
        (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) p0)
      have diff := (abs_sub_abs_le_abs_sub (vals w i : ℝ) (labels w (θ i))).trans err
      linarith
    have bw := (weightedCoefficient_le p factors l).1
    have br := (weightedCoefficient_le p factors l).2 j
    have exactWeight : √(v (θ.equivFun.symm wgt)) ≤ C := by
      apply (Real.sqrt_le_left C0).2
      have mag := (exactPlaceMagnitude θ v p basisBound wgt).trans bw
      have upper := (le_abs_self _).trans mag
      nlinarith [mul_nonneg C0 (sub_nonneg.mpr C1)]
    have approximateRow : |(evaluateAtApproximation (vals w) row : ℝ)| ≤ 2 * (C : ℝ) := by
      simp only [evaluateAtApproximation, dotProduct, Rat.cast_sum, Rat.cast_mul]
      apply (abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ i, (2 * (p : ℝ)) * |(row i : ℝ)| := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, mul_comm (2 * (p : ℝ))]
          exact mul_le_mul_of_nonneg_left (writtenBound i) (abs_nonneg _)
        _ ≤ _ := by rw [← Finset.mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left br (by norm_num)
    have scaleW : (p : ℝ) * (2⁻¹ : ℝ)^(2*k) * ∑ i, |(wgt i : ℝ)| ≤ (C : ℝ) * u^2 := by
      rw [pow2, mul_right_comm]
      exact mul_le_mul_of_nonneg_right bw (sq_nonneg _)
    have scaleR : (p : ℝ) * (2⁻¹ : ℝ)^(2*k) * ∑ i, |(row i : ℝ)| ≤ (C : ℝ) * u := by
      rw [pow2, mul_right_comm]
      exact mul_le_mul br u2 (sq_nonneg _) C0
    have scaleRoot : √((p : ℝ) * (2⁻¹ : ℝ)^(2*k) * ∑ i, |(wgt i : ℝ)|) ≤ (C : ℝ) * u := by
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

end PrimeFiltration.OneField
