import PrimeFiltration.PeriodImprovementTrialSpec

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix NumberField Module

variable {p n r u δ g j Θ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [Part3.Apps] [Pow2Rule]

omit [Part3.Apps] [Pow2Rule] in
/-- The written cut of an exactly saturated state remains the full
intersection with a field subspace. -/
theorem writtenImprovementCut_intersection (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    {I : Type} [Fintype I] (e : Fin r ≃ I) (L : HermitianLattice E I)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (J : Submodule E (I → E))
    (decode : X.map (periodReadTableau θ e) = (L.intersection J).restrictScalars ℤ)
    (ξ χ : Fin r → Fin n → ℚ) (z : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let read := periodReadTableau θ e
    let W := LinearMap.ker (dotProductBilin E E (read ξ - θ.equivFun.symm z • read χ))
    (writtenImprovementCut T X ξ χ z).map read = (L.intersection (J ⊓ W)).restrictScalars ℤ := by
  intro T read W
  have eq := writtenImprovementCut_map hz pres size e X ξ χ z
  change (writtenImprovementCut T X ξ χ z).map read = X.map read ⊓ W.restrictScalars ℤ at eq
  rw [eq, decode]
  ext x
  change (x ∈ L.carrierModule ∧ x ∈ J) ∧ x ∈ W ↔ x ∈ L.carrierModule ∧ x ∈ J ∧ x ∈ W
  exact and_assoc

set_option maxHeartbeats 1200000 in
theorem writtenImprovementTrial_cut_state (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (x : WrittenLattice n δ) (a₀ s : ℚ)
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (L : HermitianLattice E (SST ((2*j) • ω δ g)))
    (X : Submodule ℤ (Fin r → Fin n → ℚ))
    (J : Submodule E (SST ((2*j) • ω δ g) → E))
    (decode : X.map (periodReadTableau θ e) = (L.intersection J).restrictScalars ℤ)
    (ans : AllowedAnswers (WrittenImprovementSig n)) {Y : Submodule ℤ (Fin r → Fin n → ℚ)}
    (out : (writtenImprovementTrial p Θ (writeCells A) x e f a₀ s q G χ X).Out ans (some (.inr Y))) :
    ∃ J', J' ≤ J ∧ Y.map (periodReadTableau θ e) = (L.intersection J').restrictScalars ℤ := by
  classical
  obtain ⟨S,_,reply,_,result⟩ := writtenImprovementTrial_out p Θ (writeCells A) x e f
    a₀ s q G χ X ans out
  let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
  let w := writtenImprovementPlaneQuery Θ S.2.2
  unfold writtenImprovementReply at result
  rw [readPeriodCells_write] at result
  cases reply with
  | inl H =>
    change (if writtenPlaneFormAccept T a₀ w H then
      some (Sum.inl (writtenImprovementMajorant T Θ a₀ s q G χ S H)) else none) = some (Sum.inr Y) at result
    split at result
    · have eq : (Sum.inl (writtenImprovementMajorant T Θ a₀ s q G χ S H) :
          WrittenImprovementTrialResult n r) = Sum.inr Y := Option.some.inj result
      cases eq
    · contradiction
  | inr z =>
    change (if writtenPlaneLineAccept T w z then
      some (Sum.inr (writtenImprovementCut T X S.1 χ z)) else none) = some (Sum.inr Y) at result
    split at result
    · have eq := Option.some.inj result
      have cut := Sum.inr.inj eq
      subst Y
      exact ⟨_,inf_le_left,writtenImprovementCut_intersection hz pres size e L X J decode S.1 χ z⟩
    · contradiction

end PrimeFiltration.OneField
