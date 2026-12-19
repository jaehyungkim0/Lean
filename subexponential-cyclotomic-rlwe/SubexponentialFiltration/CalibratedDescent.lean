import SubexponentialFiltration.DescendingInputs
import SubexponentialFiltration.GainDescentCap
import SubexponentialFiltration.BinaryEnding

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

/-- Complete the descending sweep and retain the comparison at degree
one. Retrying the ending does not change the normalized table. -/
noncomputable def completeBinaryDescent [Part3.Apps] [Pow2Rule]
    {n : ℕ} (m J P c attempts : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n 2) (Z : ℚ) (initial : BinaryRows n) (det : BinaryDetMajorants n) :
    Alg SamplingAndCoins (Option (WrittenCovariance (n := n) (r := 2))) :=
  (descendingTable m J P c attempts T one x Z initial det).andThen fun rows =>
    Alg.tries attempts (binaryEnding m T one x (binaryRowRead rows) det)

set_option maxHeartbeats 2800000 in
theorem completeBinaryDescent_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {m n J P c attempts : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ v : Place F, ∑ i, |v (θ i)| ≤ ((n*m : ℕ) : ℝ))
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (enc : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hJ : 1 ≤ J) (hP : 1 ≤ P) {X Z : ℚ} {S : ℕ → ℚ} (hZ : 1 ≤ Z)
    (initial : BinaryRows n) (det : BinaryDetMajorants n)
    (ascending : AscendingRows θ U X S (J+1) initial)
    (oldCap : ∀ l ≤ J, ∀ k ≤ l, (2*k ≤ l ∨ J < 2*k) → X^(2*k)*S k ≤ descentTarget P c (2*l) Z)
    (detGood : ∀ a ≤ J, (U.weylN (a • ω 2 2)).IsMajorized (decodeWeylMajorant θ ⟨_,det a⟩).2)
    {δ : ℝ} (detCap : ∀ a ≤ J, (decodeWeylMajorant θ ⟨a • ω 2 2,det a⟩).2.logBound ≤ δ)
    (loss : ∀ l, 1 ≤ l → l ≤ J →
      Real.log 4 + δ/2 + Real.log (periodSquareLoss (n*m) n (l • ω 2 1)) ≤
        Real.log (((P : ℝ)*(l+1 : ℕ))^c))
    (answers : AllowedAnswers SamplingAndCoins) :
    let run := completeBinaryDescent m J P c attempts T one x Z initial det
    run.Sure answers (fun out => ∀ a ∈ out, let H := a.map θ.equivFun.symm
      U.lat.IsIntegralForm H ∧ TotLe (((1/3 : ℚ) : F) • U.T) H ∧
        TotLe H (((descentTarget P c 1 Z/2+10/9 : ℚ) : F) • U.T)) ∧
    run.prob gauss (· = none) ≤ (J : ℕ)*(1/4 : ℝ≥0∞)^attempts := by
  intro run
  have zPos : 0 < Z := zero_lt_one.trans_le hZ
  have sweep (ans : AllowedAnswers SamplingAndCoins) :=
    descendingTable_spec (m := m) (P := P) (c := c) (attempts := attempts) θ U T one x Z initial det hJ ans (fun j hj hi rows inv => by
      have input := descendingInputs hi hZ ascending inv (oldCap j hi)
      have valid (a : AllowedAnswers SamplingAndCoins) :=
        descendingStage_spec root B hB short hT one hOne x U enc v₀ (by omega : 0 < j) hP zPos
          (binaryRowRead rows) det (D := (2*j+1)*n)
          (fun a => Nat.mul_le_mul_right n (binaryDescent_rankBound a))
          (fun k hk => (input k hk).1) (fun k hk => detGood k (hk.trans hi))
          (fun k hk => by exact_mod_cast (input k hk).2) (fun k hk => detCap k (hk.trans hi))
          (loss j (by omega) hi) a
      exact ⟨fun a => (valid a).1,(valid gauss.ans).2⟩)
  have endSpec (ans : AllowedAnswers SamplingAndCoins) (rows : BinaryRows n)
      (inv : DescendingRows θ U Z P c J 1 initial rows) := by
    have input := descendingInputs hJ hZ ascending inv (oldCap 1 hJ)
    have h2 : 0 < descentTarget P c 1 Z := by
      unfold descentTarget descentEnvelope
      have : 0 < P := hP
      positivity
    have estimate (a : ℕ) (ha : a ≤ 1) :
        (decodeWeylMajorant θ ⟨(2*(1-a)) • ω 2 1,binaryRowRead rows (2*(1-a))⟩).2.logBound +
        (decodeWeylMajorant θ ⟨a • ω 2 2,det a⟩).2.logBound ≤
          Real.log (descentTarget P c 2 Z : ℝ)+δ :=
      add_le_add ((Real.log_le_log (Rat.cast_pos.mpr (input a ha).1.s_pos))
        (by exact_mod_cast (input a ha).2)) (detCap a (ha.trans hJ))
    have hlog := descentTarget_log (l := 2) (c := c) hP zPos
    have gain := descent_scale_with_envelope (l := 1) hP (loss 1 le_rfl hJ) hlog.le
    have budget : (Real.log (descentTarget P c 2 Z : ℝ)+δ)/2 +
        Real.log (periodSquareLoss (n*m) n (1 • ω 2 1)) ≤
          Real.log (descentTarget P c 1 Z : ℝ) := by
      rw [descentTarget_log (l := 1) hP zPos]
      norm_num only [Nat.cast_one] at gain ⊢
      linarith only [gain,Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    exact binaryEnding_spec root B hB hT one hOne x U enc v₀ (binaryRowRead rows) det (D := 3*n)
      (fun a => Nat.mul_le_mul_right n (binaryDescent_rankBound a))
      (fun a ha => (input a ha).1) (fun a ha => detGood a (ha.trans hJ))
      h2 estimate budget ans
  constructor
  · intro out trace a mem
    have e : out = some a := mem
    subst out
    have t : (completeBinaryDescent m J P c attempts T one x Z initial det).Out answers (some a) := trace
    unfold completeBinaryDescent at t
    obtain ⟨rows, before, after⟩ := Alg.out_andThen.mp t
    exact (endSpec answers rows ((sweep answers).1 _ before rows rfl)).1 _
      (Alg.out_tries after) a rfl
  · unfold run completeBinaryDescent
    refine (Alg.prob_andThen (sweep gauss.ans).2 (fun rows out => Alg.prob_tries
      (N := attempts) ((endSpec gauss.ans rows ((sweep gauss.ans).1 _ out rows rfl)).2))).trans_eq ?_
    have eq : (((J-1 : ℕ) : ℝ≥0∞) + 1) = J := by
      rw [← Nat.cast_one (R := ℝ≥0∞),← Nat.cast_add,Nat.sub_add_cancel hJ]
    rw [← eq, add_mul, one_mul]

end SubexponentialFiltration
