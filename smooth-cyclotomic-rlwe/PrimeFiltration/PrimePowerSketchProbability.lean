import PrimeFiltration.TableSketchEvent
import PrimeFiltration.PrimePowerProjectionPrecision
import PrimeFiltration.PrimePowerDualBound
import PrimeFiltration.PrimePowerEmbeddingTrial
import PrimeFiltration.PrimePowerSketchAccept
import PrimeFiltration.PeriodSketchHalf

namespace PrimeFiltration

open QL QL.Descent Module NumberField Matrix Finset ProbabilityTheory Real OneField
open scoped MatrixOrder

variable {p a n r u d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(a+1)} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod (p^(a+1)))}
    {table : Fin n → Fin n → Fin n → ℚ}
    {α : Type} {ι : α → Type} [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (ι a)]

/-- A trial started from the written matrix has the rounded finite-net tail
bound. Its result lies on the requested grid, with numerator magnitude
controlled by the comparison metric, rank and grid denominator. -/
theorem primePowerPrecisionTrial_failure {s : ℕ} (hz : IsPrimitiveRoot ζ (p^(a+1))) (odd : 2 < p)
    (pres : IsPrimePowerPeriodPresentation ζ F θ A) (hT : IsMultiplicationTable θ table)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow table i : ℚ)) = 1)
    (missing : PrimePowerMissingFibers A)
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
      (((p^(a+1) : ℕ) : ℝ) * ((n : ℝ) * ((2⁻¹ : ℝ)^q * (√((r : ℝ)*G) + r) +
        2 * ((r : ℝ) * (2⁻¹ : ℝ)^q))) + ((p^(a+1) : ℕ) : ℝ) / (2 * Q)) * (∑ j, ‖z j‖) ≤ loss) :
    let trial := primePowerPrecisionTrial (p^(a+1)) q Q s (writeCells A) table B
    ∃ places : Fin n ≃ Place F,
      (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob {bits |
        ¬ SketchEvent (fun w => ((B.map θ.equivFun.symm).map (places w))) (Z ∘ places) (pairs ∘ places)
          ((H + loss)^2) (√2 * ε * b + loss * (2 * H + loss))
          (fun w i => readFun θ (places w) (trial.2 bits i))} ≤
        2 * Fintype.card (Fin n) * M * s * Real.exp (-(H^2) / (4 * b)) +
          4 * Fintype.card (Fin n) * M * Real.exp (-(ε^2 * s) / 32) ∧
      ∀ bits i j a, ∃ z : ℤ, trial.2 bits i j a = z / (Q : ℚ) ∧
        |(z : ℝ)| ≤ Q * ((n : ℝ) * (3 * (√((r : ℝ)*G) + r))) + 1/2 := by
  let m := p^(a+1)
  let : NeZero m := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let factors := primePowerInputFactors table B
  let L := factors.length
  let k := factorPrecision q (factorMagnitude m factors)
  let tables := primePowerProjectionTables k table (primePowerPlaceValues m (2*k) n (writeCells A))
    (primePowerPlaceValues m (2*k + primePowerDualExtra m table) n (writeCells A)) factors
  let e := (2⁻¹ : ℝ)^q
  let U := √((r : ℝ)*G) + r
  have e0 : 0 ≤ e := by dsimp [e]; positivity
  have e1 : e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have U0 : 0 ≤ U := by dsimp [U]; positivity
  have width : (L : ℝ) ≤ r := by
    exact_mod_cast (primePowerProjectionTrial_width m (2*k) k Q s (writeCells A) table B)
  obtain ⟨places, covariance, error⟩ := primePowerProjectionTrial_precision hz odd pres hT hOne v₀ B psd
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
    primePower_traceDual_place_le hz F θ A pres missing (places w) j
  have tableDual (j w : Fin n) : |(tables.1 j w : ℝ)| ≤ 3 := by
    have diff := (abs_sub_abs_le_abs_sub (tables.1 j w : ℝ) (places w (θ.traceDual j))).trans
      (dual j w)
    change |(tables.1 j w : ℝ)| - |places w (θ.traceDual j)| ≤ e at diff
    linarith only [diff, trueDual j w, e1]
  refine ⟨places, ?_, ?_⟩
  · apply primePowerWriteEmbeddingTrial_failure hz pres places.toEmbedding Q hQ tables.1 tables.2 exactF
      e0 e0 U0 (by norm_num) hH hLoss hb hε hε4 hs dual (fun w l j => factor l j w)
      signed trueDual (fun w => ((B.map θ.equivFun.symm).map (places w))) (T ∘ places) covariance
      (fun w => upper (places w)) (Z ∘ places) (pairs ∘ places) M (fun w => num (places w))
      (fun w => num₂ (places w)) (fun w => unit (places w)) (fun w => unit₂ (places w))
      (fun w => included (places w))
    intro w z hz
    refine (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).trans
      (evalBound (places w) z hz)
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    refine add_le_add le_rfl ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right width e0) (by norm_num)
  · intro bits i j a
    let signedValues := signedRows tables.2 bits i j
    let z := gridNumerator Q ((tables.1 *ᵥ signedValues) a)
    exact ⟨z, rfl, interpolant_numerator_bound Q tables.1 signedValues (by norm_num)
      tableDual (fun w => signed bits w i j) a⟩

set_option maxHeartbeats 600000 in
/-- With the numerical budgets for a valid descent calculus, the failure
bound applies to the actual exact checks on the written trial output. -/
theorem primePowerPrecisionTrial_not_accept {s : ℕ}
    (hz : IsPrimitiveRoot ζ (p^(a+1))) (odd : 2 < p)
    (pres : IsPrimePowerPeriodPresentation ζ F θ A) (hT : IsMultiplicationTable θ table)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow table i : ℚ)) = 1)
    (missing : PrimePowerMissingFibers A)
    (v₀ : Place F) (C : Calculus F (Fin r) (Fin u) (Fin d) α ι) (valid : C.Valid)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (liftCap : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (q Q : ℕ) (hQ : 0 < Q) (hs : 0 < s) (b ρ : ℚ) {G H loss ε : ℝ}
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hLoss : 0 ≤ loss)
    (hb : 0 < b) (hε : 0 < ε) (hε4 : ε ≤ 4)
    (project : (P.map θ.equivFun.symm)ᵀ = C.projMat)
    (lift : ∀ x : Fin r → F, Matrix.ofPairs (L.map θ.equivFun.symm *ᵥ x) = C.lift₀ x)
    (projectCap : cap.map θ.equivFun.symm = (((b / 2^5 : ℚ) : F) • C.L.T))
    (liftCap_eq : liftCap.map θ.equivFun.symm = (ρ : F) • C.L'.T)
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef)
    (upper : ∀ v : Place F, ((B.map θ.equivFun.symm).map v) ≤ (b : ℝ) • C.L.T.map v)
    (diag : ∀ v : Place F, ∀ j, (b : ℝ) * (C.L.T.map v) j j ≤ G)
    (capOK : (H + loss) * 2^C.t ≤ (ρ : ℝ))
    (tolOK : C.cStar * (√2 * ε * b + loss * (2 * H + loss)) ≤ (b : ℝ) / 2^5)
    (evalBound : ∀ v : Place F, ∀ z, hermitianProduct (C.L.T.map v) z = 1 →
      (((p^(a+1) : ℕ) : ℝ) * ((n : ℝ) * ((2⁻¹ : ℝ)^q * (√((r : ℝ)*G) + r) +
        2 * ((r : ℝ) * (2⁻¹ : ℝ)^q))) + ((p^(a+1) : ℕ) : ℝ) / (2 * Q)) * (∑ j, ‖z j‖) ≤ loss) :
    let trial := primePowerPrecisionTrial (p^(a+1)) q Q s (writeCells A) table B
    (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob
      {bits | ¬ periodSketchAccept table P L B cap liftCap (trial.2 bits)} ≤
      2 * Fintype.card (Fin n) * ((3 * C.nZ : ℕ) : ℝ) * s * Real.exp (-(H^2) / (4 * (b : ℝ))) +
        4 * Fintype.card (Fin n) * ((3 * C.nZ : ℕ) : ℝ) * Real.exp (-(ε^2 * s) / 32) := by
  classical
  let read := θ.equivFun.symm
  have symmetric : (B.map read).IsSymm := by
    apply Matrix.ext
    intro i j
    apply v₀.injective
    change ((B.map read).map v₀) j i = ((B.map read).map v₀) i j
    simpa only [star_trivial] using (psd v₀).isHermitian.apply i j
  have br : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨Z, pairs, card, pairCard, unit, pairUnit, included, implies⟩ :=
    tableSketch_test_of_event (s := s) C valid (B.map read) symmetric b ρ
      (add_nonneg hH hLoss) (by positivity) capOK tolOK
  obtain ⟨places, tail, _⟩ := primePowerPrecisionTrial_failure hz odd pres hT hOne missing v₀ B psd q Q hQ hs
    (fun v => C.L.T.map v) hG hH hLoss br hε hε4 upper diag Z pairs (3 * C.nZ) card pairCard
    unit pairUnit included (fun v z hz => evalBound v z (unit v z hz))
  let trial := primePowerPrecisionTrial (p^(a+1)) q Q s (writeCells A) table B
  refine le_trans ?_ tail
  apply PMF.pr_mono
  intro bits reject event
  apply reject
  let f (l : Fin s) (j : Fin r) := read (trial.2 bits l j)
  have event' : SketchEvent (fun v : Place F => (B.map read).map v) Z pairs ((H + loss)^2)
      (√2 * ε * b + loss * (2*H + loss)) (fun v l => atPlace v (f l)) := by
    have row_eq (v : Place F) (l : Fin s) : atPlace v (f l) =
        readFun θ v ((primePowerPrecisionTrial (p^(a+1)) q Q s (writeCells A) table B).2 bits l) := by
      funext j
      rfl
    refine ⟨?_, ?_⟩
    · intro v l z hz
      have atW := event.1 (places.symm v) l z
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, row_eq] using
        atW (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hz)
    · intro v z hz
      have atW := event.2 (places.symm v) z
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, row_eq] using
        atW (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hz)
  have passed := implies f event'
  have iff : periodSketchAccept table P L B cap liftCap (trial.2 bits) ↔ _ :=
    primePowerSketchAccept_iff hT P L B cap liftCap (trial.2 bits)
  apply iff.2
  rw [project, projectCap, liftCap_eq]
  change AbsLe (C.proj _) _ ∧ _
  exact ⟨passed.1, fun l => (lift (f l)).symm ▸ passed.2 l⟩

/-- An exact written sketch trial rejects with probability at most one
half, given a valid descent calculus and the specified metric, loss and
sample bounds. Both arithmetic precisions and the mesh are computed. -/
theorem primePowerSketch_reject_half {s : ℕ}
    (hz : IsPrimitiveRoot ζ (p^(a+1))) (odd : 2 < p)
    (pres : IsPrimePowerPeriodPresentation ζ F θ A) (hT : IsMultiplicationTable θ table)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow table i : ℚ)) = 1)
    (missing : PrimePowerMissingFibers A)
    (v₀ : Place F) (C : Calculus F (Fin r) (Fin u) (Fin d) α ι) (valid : C.Valid)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (liftCap : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (hs : 0 < s) (b ρ G M loss : ℚ) {H ε : ℝ}
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hLoss : 0 < loss) (hH : 0 ≤ H)
    (hb : 0 < b) (hε : 0 < ε) (hε4 : ε ≤ 4)
    (project : (P.map θ.equivFun.symm)ᵀ = C.projMat)
    (lift : ∀ x : Fin r → F, Matrix.ofPairs (L.map θ.equivFun.symm *ᵥ x) = C.lift₀ x)
    (projectCap : cap.map θ.equivFun.symm = (((b / 2^5 : ℚ) : F) • C.L.T))
    (liftCap_eq : liftCap.map θ.equivFun.symm = (ρ : F) • C.L'.T)
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef)
    (upper : ∀ v : Place F, ((B.map θ.equivFun.symm).map v) ≤ (b : ℝ) • C.L.T.map v)
    (diag : ∀ v : Place F, ∀ j, (b : ℝ) * (C.L.T.map v) j j ≤ (G : ℝ))
    (coord : ∀ v : Place F, ∀ z, hermitianProduct (C.L.T.map v) z = 1 → ∑ j, ‖z j‖ ≤ (M : ℝ))
    (capOK : (H + (loss : ℝ)) * 2^C.t ≤ (ρ : ℝ))
    (tolOK : C.cStar * (√2 * ε * b + (loss : ℝ) * (2 * H + loss)) ≤ (b : ℝ) / 2^5)
    (rowSize : 4*(b : ℝ)*log (8*((n : ℝ)+1)*((3 * C.nZ : ℕ)+1)*(s+1)) ≤ H^2)
    (sampleCount : 32*log (16*((n : ℝ)+1)*((3 * C.nZ : ℕ)+1)) ≤ ε^2*s) :
    let q := sketchBudgetExponent (p^(a+1)) n r G M loss
    let trial := primePowerPrecisionTrial (p^(a+1)) q (2^q) s (writeCells A) table B
    (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob
      {bits | ¬ periodSketchAccept table P L B cap liftCap (trial.2 bits)} ≤ 1/2 := by
  let q := sketchBudgetExponent (p^(a+1)) n r G M loss
  have g0 : (0 : ℝ) ≤ G := by exact_mod_cast hG
  have d0 : (0 : ℝ) ≤ loss := by exact_mod_cast hLoss.le
  have eval (v : Place F) (z : Fin r → ℂ) (hz : hermitianProduct (C.L.T.map v) z = 1) :=
    sketchBudgetExponent_correct (p^(a+1)) n r G M loss hG hM hLoss
      (Finset.sum_nonneg (fun j _ => norm_nonneg (z j))) (coord v z hz)
  refine (primePowerPrecisionTrial_not_accept hz odd pres hT hOne missing v₀ C valid P L B cap liftCap q (2^q)
    (by positivity) hs b ρ g0 hH d0 hb hε hε4 project lift projectCap liftCap_eq psd upper diag capOK tolOK eval).trans ?_
  simpa only [Fintype.card_fin] using sketchTail_half (n := n) (s := s) (M := 3 * C.nZ)
    (b := (b : ℝ)) (by exact_mod_cast hb) rowSize sampleCount

end PrimeFiltration
