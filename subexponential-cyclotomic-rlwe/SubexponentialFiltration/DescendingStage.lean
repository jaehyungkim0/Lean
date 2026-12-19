import SubexponentialFiltration.DescentEnvelope

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

/-- The descent target is computed exactly, so resetting its bit lengths
does not depend on the previous representatives of the tensor forms. -/
def descentTarget (P c l : ℕ) (Z : ℚ) : ℚ := Z^l*descentEnvelope P c l

noncomputable def descendingStage [Part3.Apps] [Pow2Rule] {n : ℕ} (m l P c : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2)
    (Z : ℚ) (row : BinaryRowMajorants n) (det : BinaryDetMajorants n) :
    Alg SamplingAndCoins (Option (NormalizedRow n (l • ω 2 1))) :=
  binaryNormalizeAttempt m T one x (l • ω 2 1) (descentTarget P c l Z)
    (binaryDescent m l T one x row det)

theorem descentTarget_log {P c l : ℕ} {Z : ℚ} (hP : 1 ≤ P) (hZ : 0 < Z) :
    Real.log (descentTarget P c l Z : ℝ) =
      (l : ℝ)*Real.log (Z : ℝ)+Real.log (descentEnvelope P c l : ℝ) := by
  have env : (0 : ℝ) < descentEnvelope P c l := by
    unfold descentEnvelope
    have : 0 < P := by omega
    positivity
  unfold descentTarget
  push_cast
  rw [Real.log_mul (pow_ne_zero _ (Rat.cast_ne_zero.mpr hZ.ne')) env.ne',Real.log_pow]

set_option maxHeartbeats 1600000 in
theorem descendingStage_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {m n D P c l : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (root : IsPrimitiveRoot ζ m)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ v : Place F, ∑ i, |v (θ i)| ≤ ((n*m : ℕ) : ℝ))
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (enc : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hl : 0 < l) (hP : 1 ≤ P) {Z : ℚ} (hZ : 0 < Z)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (bound : ∀ a : Path (l • ω 2 1) (l • ω 2 1), writtenShapeRank a.shape*n ≤ D)
    (rowGood : ∀ a ≤ l, (U.weylN ((2*(l-a)) • ω 2 1)).IsMajorized
      (decodeWeylMajorant θ ⟨_,row (2*(l-a))⟩).2)
    (detGood : ∀ a ≤ l, (U.weylN (a • ω 2 2)).IsMajorized
      (decodeWeylMajorant θ ⟨_,det a⟩).2)
    {δ : ℝ}
    (rowCap : ∀ a ≤ l, ((row (2*(l-a))).2.2 : ℝ) ≤ descentTarget P c (2*l) Z)
    (detCap : ∀ a ≤ l, (decodeWeylMajorant θ ⟨a • ω 2 2,det a⟩).2.logBound ≤ δ)
    (loss : Real.log 4 + δ/2 + Real.log (periodSquareLoss (n*m) n (l • ω 2 1)) ≤
      Real.log (((P : ℝ)*(l+1 : ℕ))^c))
    (answers : AllowedAnswers SamplingAndCoins) :
    let ν := l • ω 2 1
    let run := descendingStage m l P c T one x Z row det
    run.Sure answers (fun out => ∀ a ∈ out,
      (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,a⟩).2 ∧ a.2.2 = descentTarget P c l Z) ∧
    run.prob gauss (· = none) ≤ 1/4 := by
  intro ν run
  let target := descentTarget P c l Z
  let t₀ := descentTarget P c (2*l) Z
  let raw := binaryDescent m l T one x row det
  have estimate (a : ℕ) (ha : a ≤ l) :
      (decodeWeylMajorant θ ⟨(2*(l-a)) • ω 2 1,row (2*(l-a))⟩).2.logBound +
      (decodeWeylMajorant θ ⟨a • ω 2 2,det a⟩).2.logBound ≤ Real.log (t₀ : ℝ)+δ :=
    add_le_add (Real.log_le_log (Rat.cast_pos.mpr (rowGood a ha).s_pos) (rowCap a ha))
      (detCap a ha)
  have spec (ans : AllowedAnswers SamplingAndCoins) :=
    binaryDescent_spec root B hB hT one hOne x U enc v₀ hl row det bound rowGood detGood estimate ans
  refine ⟨binaryNormalizeAttempt_sound hT one hOne short x U enc v₀ ν target raw answers
    ((spec answers).1.sure.mono (fun _ h a mem => (h a mem).1)), ?_⟩
  refine (binaryNormalizeAttempt_prob T one x ν target raw gauss ?_).trans (spec gauss.ans).2
  intro a out
  obtain ⟨good,cap,_,_⟩ := (spec gauss.ans).1.sure _ out a rfl
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  change 4*((a.2.2 : ℚ) : ℝ) ≤ (target : ℝ)
  have s : (0 : ℝ) < (a.2.2 : ℚ) := Rat.cast_pos.mpr good.s_pos
  have targetPos : (0 : ℝ) < target := by
    have : 0 < P := by omega
    have : (0 : ℝ) < (Z : ℝ) := Rat.cast_pos.mpr hZ
    dsimp [target,descentTarget,descentEnvelope]
    push_cast
    positivity
  apply (Real.log_le_log_iff (mul_pos (by norm_num) s) targetPos).mp
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) s.ne', descentTarget_log hP hZ]
  have t₀log : Real.log (t₀ : ℝ) ≤ (2*l : ℕ)*Real.log (Z : ℝ)+
      Real.log (descentEnvelope P c (2*l) : ℝ) := (descentTarget_log hP hZ).le
  have done := descent_scale_with_envelope hP loss t₀log
  change Real.log (a.2.2 : ℝ) ≤ (Real.log (t₀ : ℝ)+δ)/2+_ at cap
  linarith only [done,cap]

end SubexponentialFiltration
