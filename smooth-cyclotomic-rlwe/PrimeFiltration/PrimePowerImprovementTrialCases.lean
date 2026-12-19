import PrimeFiltration.PrimePowerImprovementDrawCases
import PrimeFiltration.PrimePowerImprovementTrialProb

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module OneField
open scoped ENNReal

variable {p a n r u δ g j Θ : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a+1)} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod (p ^ (a+1)))}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 2000000 in
theorem primePowerImprovementTrial_form_prob (hz : IsPrimitiveRoot ζ (p ^ (a+1))) (odd : 2 < p)
    (pres : IsPrimePowerPeriodPresentation ζ E θ A) (traceData : PrimePowerRealTraceData p a θ)
    (hT : IsMultiplicationTable θ T)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s : ℚ} (hs : 0 < s) (hΘ : 0 < Θ)
    (large : 2048*((primePowerWrittenTraceDenominator T*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9 * (Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t) * Real.log (80*(finrank ℚ E : ℝ)*C.nZ) *
        (128*((primePowerWrittenTraceDenominator T*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun t => θ.equivFun.symm (χ (e.symm t))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (a₀ : ℚ) (pol : IsPow2 (Θ : ℚ))
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ pol a₀ t a} ≤ failure)
    (Θlarge : 264 ≤ Θ)
    (budget : 34*(p : ℝ)*Real.exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound (primePowerWrittenTraceDenominator T*p) (finrank ℚ E) Θ ≤ 1/8)
    (noLine : let C := calculus U hg j
      ∀ X : C.L.Saturated, moduleRank X.1 = 1 →
      (Metric.ofE _ (periodImprovementLinePositive hΘ hs quadric)).degree X.1 ≤ 0) :
    (primePowerImprovementTrial p (p^(a+1)) Θ T x e f a₀ s q G χ X).prob (gauss.add laws)
      (fun o => ∀ out ∈ o, ¬out.isLeft) ≤ 5/16 + ENNReal.ofReal failure := by
  let Bad (S : WrittenImprovementSample n r) :=
    ∃ L, (writtenImprovementPlaneRead θ Θ pol S.2.2).IsLine L
  obtain ⟨B, hB⟩ := pres.2.1
  have draw := primePowerImprovementDraw_noLine hz odd pres traceData hT x U hx v₀ hg hj e f q G χ hs
    hΘ large tailBudget quadric pol Θlarge budget noLine
  apply primePowerImprovementTrial_prob hT traceData B hB x e f q G χ s a₀ pol X laws
    Bad (fun out => out.isLeft) (5/16) failure draw plane
  intro S safe
  exact ⟨fun _ _ => rfl, fun _ correct => (safe ⟨_,correct⟩).elim⟩

set_option maxHeartbeats 2000000 in
theorem primePowerImprovementTrial_decrease_prob (hz : IsPrimitiveRoot ζ (p ^ (a+1))) (odd : 2 < p)
    (pres : IsPrimePowerPeriodPresentation ζ E θ A) (traceData : PrimePowerRealTraceData p a θ)
    (hT : IsMultiplicationTable θ T)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s : ℚ} (hs : 0 < s) (hΘ : 0 < Θ)
    (large : 2048*((primePowerWrittenTraceDenominator T*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9 * (Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t) * Real.log (80*(finrank ℚ E : ℝ)*C.nZ) *
        (128*((primePowerWrittenTraceDenominator T*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun t => θ.equivFun.symm (χ (e.symm t))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (a₀ : ℚ) (pol : IsPow2 (Θ : ℚ))
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ pol a₀ t a} ≤ failure)
    (rank : 2 ≤ finrank E (Submodule.span E (X.map (periodReadTableau θ e) : Set (SST ((2*j) • ω δ g) → E)))) :
    let read := periodReadTableau θ e
    let rankOf (Y : Submodule ℤ (Fin r → Fin n → ℚ)) := finrank E (Submodule.span E (Y.map read : Set (SST ((2*j) • ω δ g) → E)))
    (primePowerImprovementTrial p (p^(a+1)) Θ T x e f a₀ s q G χ X).prob (gauss.add laws)
      (fun o => ∀ out ∈ o, ¬out.elim (fun _ => True) (fun Y => rankOf Y < rankOf X)) ≤
        15/16 + ENNReal.ofReal failure := by
  classical
  intro read rankOf
  let J := Submodule.span E (X.map read : Set (SST ((2*j) • ω δ g) → E))
  let χ₀ := read χ
  obtain ⟨y,yMem,ne,kernel⟩ := periodCut_exists_kernel_vector J χ₀ rank
  let Bad (S : WrittenImprovementSample n r) := read S.1 ⬝ᵥ y = 0
  obtain ⟨B, hB⟩ := pres.2.1
  have draw := primePowerImprovementDraw_vanish hz odd pres traceData hT x U hx v₀ hg hj e f q G χ hs
    hΘ large tailBudget quadric ne kernel
  apply primePowerImprovementTrial_prob hT traceData B hB x e f q G χ s a₀ pol X laws
    Bad (fun out => out.elim (fun _ => True) (fun Y => rankOf Y < rankOf X)) (15/16) failure draw plane
  intro S notBad
  refine ⟨fun _ _ => trivial, fun z _ => ?_⟩
  let Y := writtenImprovementCut T X S.1 χ z
  let w := θ.equivFun.symm z
  let ker := LinearMap.ker (dotProductBilin E E (read S.1 - w • χ₀))
  change rankOf Y < rankOf X
  have incl : Submodule.span E (Y.map read : Set (SST ((2*j) • ω δ g) → E)) ≤ J ⊓ ker := by
    apply Submodule.span_le.2
    intro a ha
    change a ∈ Y.map read at ha
    rw [primePowerImprovementCut_map hT e X S.1 χ z] at ha
    exact ⟨Submodule.subset_span ha.1,ha.2⟩
  exact (Submodule.finrank_mono incl).trans_lt
    (periodCut_finrank_lt J (read S.1) χ₀ w yMem kernel notBad)

end PrimeFiltration
