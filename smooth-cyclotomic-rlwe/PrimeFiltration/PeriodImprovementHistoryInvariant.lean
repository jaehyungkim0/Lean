import PrimeFiltration.PeriodImprovementCutHistory

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix Module

variable {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1500000 in
theorem writtenImprovementAdvanceTrial_next {hg : g ∈ Set.Ioo 0 δ} (p Θ : ℕ)
    (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X Y : WrittenImprovementState n r)
    (ansG : AllowedAnswers SamplingAndCoins) (ansP : AllowedAnswers (writtenPlaneSig n))
    (pass : (writtenImprovementAdvanceTrial (hg := hg) p Θ cells x e f a₀ s degree T q G χ X).Out
      (ansG.add ansP) (some (.inl Y))) :
    let table := periodMultiplicationTable p (readPeriodCells n cells)
    finrank ℤ Y < finrank ℤ X ∧
      ∃ (S : WrittenImprovementSample n r) (z : Fin n → ℚ),
        (writtenImprovementDraw p Θ cells x e f s q G χ).Out ansG (some S) ∧
        ansP (writtenImprovementPlaneQuery Θ S.2.2) (.inr z) ∧
        Y = writtenImprovementCut table X S.1 χ z := by
  classical
  intro table
  obtain ⟨raw, rawOut, post⟩ := writtenImprovementAdvanceTrial_out p Θ cells x e f
    a₀ s degree T q G χ X (ansG.add ansP) pass
  let Next := WrittenImprovementState n r ⊕ WrittenImprovementResult n r
  cases raw with
  | inl c =>
    change some (Sum.inr (.inl (writtenImprovementNormalize p table T (s/(Θ : ℚ)^2) c)) : Next) =
      some (Sum.inl Y) at post
    have eq := Option.some.inj post
    cases eq
  | inr Z =>
    change (if n < finrank ℤ Z ∧ finrank ℤ Z < finrank ℤ X then some (Sum.inl Z : Next)
      else (writtenImprovementEndpointTest (hg := hg) e table T Z degree).map
        (fun y => (Sum.inr (.inr y) : Next))) = some (Sum.inl Y) at post
    split at post
    · rename_i decreasing
      have eq := Sum.inl.inj (Option.some.inj post)
      subst Y
      refine ⟨decreasing.2, ?_⟩
      obtain ⟨S,draw,a,answered,result⟩ := writtenImprovementTrial_out p Θ cells x e f
        a₀ s q G χ X (ansG.add ansP) rawOut
      cases a with
      | inl H =>
        change (if writtenPlaneFormAccept table a₀ (writtenImprovementPlaneQuery Θ S.2.2) H then
          some (Sum.inl (writtenImprovementMajorant table Θ a₀ s q G χ S H) :
            WrittenImprovementTrialResult n r) else none) = some (Sum.inr Z) at result
        split at result
        · have he := Option.some.inj result
          cases he
        · contradiction
      | inr z =>
        change (if writtenPlaneLineAccept table (writtenImprovementPlaneQuery Θ S.2.2) z then
          some (Sum.inr (writtenImprovementCut table X S.1 χ z) :
            WrittenImprovementTrialResult n r) else none) = some (Sum.inr Z) at result
        split at result
        · exact ⟨S,z,draw,answered,(Sum.inr.inj (Option.some.inj result)).symm⟩
        · contradiction
    · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.1 post
      cases eq

end PrimeFiltration.OneField
