import PrimeFiltration.SmoothTotientSketchBudget
import PrimeFiltration.SmoothTotientSketchProbability
import PrimeFiltration.TableSketchEvent

namespace PrimeFiltration

open QL QL.Descent Module NumberField Matrix Finset ProbabilityTheory Real OneField
open scoped MatrixOrder

variable {m n r u d : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {basis : Basis (Fin n) ℤ (𝓞 F)} {table : Fin n → Fin n → Fin n → ℚ}
    {α : Type} {ι : α → Type} [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (ι a)]

local notation "θ" => basis.localizationLocalization ℚ (nonZeroDivisors ℤ) F

theorem smoothPrecisionTrial_not_accept {s : ℕ}
    (root : IsPrimitiveRoot ζ m)
    (D : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ j, D.col j = (root.powerBasis ℚ).basis.equivFun ((basis j : F) : K))
    (short : ∀ (w : Place F) j, |w (basis j : F)| ≤ m)
    (hT : IsMultiplicationTable θ table)
    (v₀ : Place F) (C : Calculus F (Fin r) (Fin u) (Fin d) α ι) (valid : C.Valid)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (liftCap : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (q Q : ℕ) (hQ : 0 < Q) (hs : 0 < s) (b ρ : ℚ) {G H loss ε : ℝ}
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hLoss : 0 ≤ loss)
    (hb : 0 < b) (hε : 0 < ε) (hε4 : ε ≤ 4)
    (project : (P.map (θ).equivFun.symm)ᵀ = C.projMat)
    (lift : ∀ x : Fin r → F, Matrix.ofPairs (L.map (θ).equivFun.symm *ᵥ x) = C.lift₀ x)
    (projectCap : cap.map (θ).equivFun.symm = (((b / 2^5 : ℚ) : F) • C.L.T))
    (liftCap_eq : liftCap.map (θ).equivFun.symm = (ρ : F) • C.L'.T)
    (psd : ∀ v : Place F, ((B.map (θ).equivFun.symm).map v).PosSemidef)
    (upper : ∀ v : Place F, ((B.map (θ).equivFun.symm).map v) ≤ (b : ℝ) • C.L.T.map v)
    (diag : ∀ v : Place F, ∀ j, (b : ℝ) * (C.L.T.map v) j j ≤ G)
    (capOK : (H + loss) * 2^C.t ≤ (ρ : ℝ))
    (tolOK : C.cStar * (√2 * ε * b + loss * (2 * H + loss)) ≤ (b : ℝ) / 2^5)
    (evalBound : ∀ v : Place F, ∀ z, hermitianProduct (C.L.T.map v) z = 1 →
      (((n*m : ℕ) : ℝ) * ((n : ℝ) * ((2⁻¹ : ℝ)^q * (√((r : ℝ)*G) + r) +
        ((n : ℝ)*m)^n * ((r : ℝ) * (2⁻¹ : ℝ)^q))) + ((n*m : ℕ) : ℝ) / (2 * Q)) * (∑ j, ‖z j‖) ≤ loss) :
    let trial := smoothPrecisionTrial m q Q s D table B
    (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob
      {bits | ¬ periodSketchAccept table P L B cap liftCap (trial.2 bits)} ≤
      2 * Fintype.card (Fin n) * ((3 * C.nZ : ℕ) : ℝ) * s * Real.exp (-(H^2) / (4 * (b : ℝ))) +
        4 * Fintype.card (Fin n) * ((3 * C.nZ : ℕ) : ℝ) * Real.exp (-(ε^2 * s) / 32) := by
  classical
  let read := (θ).equivFun.symm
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
  obtain ⟨places, tail, _⟩ := smoothPrecisionTrial_failure root F basis D cols short table hT v₀ B psd q Q hQ hs
    (fun v => C.L.T.map v) hG hH hLoss br hε hε4 upper diag Z pairs (3 * C.nZ) card pairCard
    unit pairUnit included (fun v z hz => evalBound v z (unit v z hz))
  let trial := smoothPrecisionTrial m q Q s D table B
  refine le_trans ?_ tail
  apply PMF.pr_mono
  intro bits reject event
  apply reject
  let f (l : Fin s) (j : Fin r) := read (trial.2 bits l j)
  have event' : SketchEvent (fun v : Place F => (B.map read).map v) Z pairs ((H + loss)^2)
      (√2 * ε * b + loss * (2*H + loss)) (fun v l => atPlace v (f l)) := by
    have row_eq (v : Place F) (l : Fin s) : atPlace v (f l) =
        readFun θ v ((smoothPrecisionTrial m q Q s D table B).2 bits l) := by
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
theorem smoothSketch_reject_half {s : ℕ}
    (root : IsPrimitiveRoot ζ m)
    (D : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ j, D.col j = (root.powerBasis ℚ).basis.equivFun ((basis j : F) : K))
    (short : ∀ (w : Place F) j, |w (basis j : F)| ≤ m)
    (hT : IsMultiplicationTable θ table)
    (v₀ : Place F) (C : Calculus F (Fin r) (Fin u) (Fin d) α ι) (valid : C.Valid)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (liftCap : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (hs : 0 < s) (b ρ G M loss : ℚ) {H ε : ℝ}
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hLoss : 0 < loss) (hH : 0 ≤ H)
    (hb : 0 < b) (hε : 0 < ε) (hε4 : ε ≤ 4)
    (project : (P.map (θ).equivFun.symm)ᵀ = C.projMat)
    (lift : ∀ x : Fin r → F, Matrix.ofPairs (L.map (θ).equivFun.symm *ᵥ x) = C.lift₀ x)
    (projectCap : cap.map (θ).equivFun.symm = (((b / 2^5 : ℚ) : F) • C.L.T))
    (liftCap_eq : liftCap.map (θ).equivFun.symm = (ρ : F) • C.L'.T)
    (psd : ∀ v : Place F, ((B.map (θ).equivFun.symm).map v).PosSemidef)
    (upper : ∀ v : Place F, ((B.map (θ).equivFun.symm).map v) ≤ (b : ℝ) • C.L.T.map v)
    (diag : ∀ v : Place F, ∀ j, (b : ℝ) * (C.L.T.map v) j j ≤ (G : ℝ))
    (coord : ∀ v : Place F, ∀ z, hermitianProduct (C.L.T.map v) z = 1 → ∑ j, ‖z j‖ ≤ (M : ℝ))
    (capOK : (H + (loss : ℝ)) * 2^C.t ≤ (ρ : ℝ))
    (tolOK : C.cStar * (√2 * ε * b + (loss : ℝ) * (2 * H + loss)) ≤ (b : ℝ) / 2^5)
    (rowSize : 4*(b : ℝ)*log (8*((n : ℝ)+1)*((3 * C.nZ : ℕ)+1)*(s+1)) ≤ H^2)
    (sampleCount : 32*log (16*((n : ℝ)+1)*((3 * C.nZ : ℕ)+1)) ≤ ε^2*s) :
    let q := smoothSketchExponent m n r G M loss
    let trial := smoothPrecisionTrial m q (2^q) s D table B
    (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob
      {bits | ¬ periodSketchAccept table P L B cap liftCap (trial.2 bits)} ≤ 1/2 := by
  let q := smoothSketchExponent m n r G M loss
  have g0 : (0 : ℝ) ≤ G := by exact_mod_cast hG
  have d0 : (0 : ℝ) ≤ loss := by exact_mod_cast hLoss.le
  have eval (v : Place F) (z : Fin r → ℂ) (hz : hermitianProduct (C.L.T.map v) z = 1) :=
    smoothSketchExponent_correct m n r G M loss hG hM hLoss
      (Finset.sum_nonneg (fun j _ => norm_nonneg (z j))) (coord v z hz)
  refine (smoothPrecisionTrial_not_accept root D cols short hT v₀ C valid P L B cap liftCap q (2^q)
    (by positivity) hs b ρ g0 hH d0 hb hε hε4 project lift projectCap liftCap_eq psd upper diag capOK tolOK eval).trans ?_
  simpa only [Fintype.card_fin] using sketchTail_half (n := n) (s := s) (M := 3 * C.nZ)
    (b := (b : ℝ)) (by exact_mod_cast hb) rowSize sampleCount

end PrimeFiltration
